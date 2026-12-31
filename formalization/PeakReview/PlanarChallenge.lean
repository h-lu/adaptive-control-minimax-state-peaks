module
public import Mathlib.Computability.Partrec
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Topology.MetricSpace.Closeds
/-! Six planar targets. The explicit numeral instance is the one used in Statement. -/
@[expose] public section
noncomputable section
open Filter Matrix
open scoped ENNReal Topology
open Classical
namespace StatePeaks
variable {n:ℕ}(D:ℝ)
open ENNReal (ofReal)
scoped notation "RR"=>ℝ
scoped notation "NN"=>ℕ
scoped notation "ZZ"=>ℤ
scoped notation "F2"=>Fin 2
scoped notation "dot"=>dotProduct
abbrev Vec(n:NN):=Fin n->RR
abbrev Plant(n:NN):=Matrix (Fin n) (Fin n) RR
scoped notation "Pl"=>Plant
abbrev Rows(n:NN):=Fin n->Set (Vec n)
scoped notation "Rs"=>Rows
section
variable (F:Rs n)
def box(n:NN)(D:RR):Set (Vec n):={a | ∀i,|a i|<=D}
def prior(n:NN)(D:RR):Rs n:=λ_=>box n D
def fits(F:Rs n)(A:Pl n):=∀i,A i∈F i
abbrev Policy(n:NN):=List (Vec n)->Vec n
scoped notation "Pol"=>Policy
abbrev Noise(n:NN):=NN->Vec n
scoped notation "No"=>Noise
variable (K:Pol n)(A:Pl n)(w:No n)(x:Vec n)
def legal:=∀t,‖w t‖<=1
def lastState(h:List (Vec n)):=h.getLastD 0
def path(K:Pol n)(A:Pl n)(w:No n)(x:Vec n):NN->List (Vec n)|0=>[x]|t+1=>let h:=path K A w x t;h++[A*ᵥ lastState h+K h+w t]
def state(t:NN):=lastState (path K A w x t)
def allCost(K:Pol n):=⨆A:{B//fits F B},⨆w:{v:No n//legal v},⨆t:NN,ofReal ‖state K A.val w.val x t‖
def cost(K:Pol n)(T:NN):=⨆A:{B//fits F B},⨆w:{v:No n//legal v},⨆t:Fin (T+1),ofReal ‖state K A.val w.val x t.val‖
def allValue:=⨅K:Pol n,allCost F x K
def value(T:NN):=⨅K:Pol n,cost F x K T
def peak(K:Pol n):=allCost (prior n D) 0 K
def through(K:Pol n)(T:NN):=cost (prior n D) 0 K T
def gamma(n:NN)(D:RR):=allValue (prior n D) 0
def V(n T:NN)(D:RR):=value (prior n D) 0 T
def update(x y:Vec n):Rs n:=λi=>{a∈F i | |dot a x-y i|<=1}
def populated:=∀i,(F i).Nonempty
def good(F:Rs n):=∀i,(F i).Nonempty/\IsCompact (F i)/\Convex RR (F i)/\F i⊆box n D
structure Observation(n:NN) where
 regressor:Vec n
 residual:Vec n
def past(h:List (Vec n)):List (Observation n):=(List.range (h.length-1)).map λj=>⟨h[j]?.getD 0,h[j+1]?.getD 0-K (h.take (j+1))⟩
def posterior(o:List (Observation n)):Rs n:=λi=>{a∈F i | ∀r∈o,|dot a r.regressor-r.residual i|<=1}
def rowsAt(h:List (Vec n)):=posterior F (past K h)
def fromRule(R:List (Observation n)->Vec n->Vec n):Pol n:=λh=>let o:=(List.range (h.length-1)).foldl (λa j=>let x:=h[j]?.getD 0;a++[⟨x,h[j+1]?.getD 0-R a x⟩]) [];R o (lastState h)
def axis(i:Fin n):Vec n:=λj=>if j=i then 1 else 0
def evals(S:Set (Vec n))(x:Vec n):Set RR:=(λa=>dot a x) '' S
def mid(I:Set RR):=(sSup I+sInf I)/2
def rad(I:Set RR):=(sSup I-sInf I)/2
def center(S:Set (Vec n)):Vec n:=λj=>mid (evals S (axis j))
def predict:Vec n:=λi=>-mid (evals (F i) x)
def coefficients:Vec n:=λi=>-dot (center (F i)) x
def onRows(action:Rs n->Vec n->Vec n)(x:Vec n):Vec n:=if populated F then action F x else 0
def functional(n:NN)(D:RR):Pol n:=fromRule λo x=>onRows (posterior (prior n D) o) predict x
def coefficient(n:NN)(D:RR):Pol n:=fromRule λo x=>onRows (posterior (prior n D) o) coefficients x
def recent(n:NN)(D:RR):Pol n:=fromRule λo x=>onRows (posterior (prior n D) (o.drop (o.length-n))) predict x
def realizes(K:Pol n)(h:List (Vec n)):=∃(A:Pl n) (w:No n),fits F A/\legal w/\path K A w x (h.length-1)=h/\∀j,h.length-1<=j->w j=0
def segment(v:NN->Vec n)(t:NN):=(List.range (t+1)).map v
def observations:Set (Vec n):={y | ∀i,∃a∈F i,|dot a x-y i|<=1}
def H(k:NN):RR:=if k=0 then 1 else sSup {v | ∃A:Pl k,fits (prior k 1) A/\v=|A.det|}
def poly(n:NN)(D:RR):=∑k∈Finset.range (n+1),(n.choose k:RR)*H (k+1)*H k*D^k
def lowerExtra:RR:=if 1<=D then 2 else 1
def horizon(n:NN):=n*(n+1)+3
def factor(n:NN):=4*H (n+1)*H n
def common(n:NN)(c:RR):=(∀D:RR,0<=D->gamma n D≠⊤/\V n (horizon n) D≠⊤)/\Tendsto (λD:RR=>(gamma n D).toReal/D^n) atTop (𝓝 c)/\Tendsto (λD:RR=>(V n (horizon n) D).toReal/D^n) atTop (𝓝 c)
def within(b B y r:RR):=b*r<=y/\y<=B*r
abbrev RootCode:=List ZZ×ZZ×ZZ×NN
def horner(cs:List ZZ)(x:RR):=cs.foldr (λz v=>(z:RR)+x*v) 0
def specifies(p:RootCode)(c:RR):=let d:=(p.2.2.2:RR)+1;let I:=Set.Ioo ((p.2.1:RR)/d) ((p.2.2.1:RR)/d);(∃x,horner p.1 x≠0)/\c∈I/\horner p.1 c=0/\∀z∈I,horner p.1 z=0->z=c
def worst(k:NN)(F:Rs n)(x u:Vec n):=⨆y:observations F x,value (update F x y.val) (u+y.val) k
def feasibleFirst(L:RR):Set (Vec n):={u | ∃K:Pol n,K [x]=u/\allCost F x K<=ofReal L}
def safeFirst(L:RR):Set (Vec n):=⋂ k:NN,{u|worst k F x u<=ofReal L}
def lexFirst(S:Set (Vec n))(u:Vec n):=u∈S/\∀v∈S,u=v\/∃i,u i<v i/\∀j,j< i->u j=v j
def stationary(σ:Rs n->Vec n->Vec n)(F:Rs n):Pol n:=fromRule λo x=>σ (posterior F o) x
def rowLimit(Fseq:NN->Rs n)(F:Rs n):=∀i,Tendsto (λj=>Metric.hausdorffDist (Fseq j i) (F i)) atTop (𝓝 0)
def game(D L:RR) (n:NN):NN->Vec n->List (Observation n)->List (Vec n)->Prop|0,_,o,xs=>∀A:Pl n,fits (posterior (prior n D) o) A->∀z∈xs,‖z‖<=L|t+1,x,o,xs=>∃u:Vec n,∀z:Vec n,game D L n t z (o++[⟨x,z-u⟩]) (xs++[z])
abbrev Bivariate:=List (ZZ×NN×NN)
abbrev SignFormula:=List (List (Bool×Bivariate))
def evaluate(p:Bivariate)(x y:RR):=(p.map λa=>(a.1:RR)*x^a.2.1*y^a.2.2).sum
def holds(f:SignFormula)(x y:RR):=∃clause∈f,∀p∈clause,(p.1=true↔0<=evaluate p.2 x y)
abbrev Point:=Vec 2
scoped notation "Pt"=>Point
def P:=1+2*D+2*D^2
section
theorem Claim.joint._proof_1:(2+1).AtLeastTwo:=Nat.instAtLeastTwoHAddOfNat 2
attribute [local instance] Claim.joint._proof_1
def passivePeak:=1+2*D+3*D^2
def cubic(d:RR):=2*d^3-d^2-d-1
def threshold:=sInf {d:RR|0<d/\cubic d=0}
def allowedFirst(u:Pt):=(D=0/\u=0)\/(0<D/\∃(i:F2) (β:RR),u=β•axis i/\|β|<=min (2*D) (max (1-2*D) 0/(3*D)))
def sign(x:RR):RR:=if x<0 then-1 else 1
def other(i:F2):F2:=if i=0 then 1 else 0
abbrev Radii:=F2->Pt
def widths(F:Rs 2):Radii:=λi j=>rad (evals (F i) (axis j))/D
def oriented(prev z:Pt)(now:Radii)(i:F2):=let j:=other i;let m':=D*prev i;let n':=D*prev j;let m:=|m'|;let b:=|n'|;let s:=|z i|;let t:=|z j|;0<z i*z j*m'*n'/\s<=7/5/\3<=t/\t<=4/\b*s<=m*t/\max (now j j) (now j i)<=4/25
def trigger(prev z:Pt)(old now:Radii)(i:F2):=let j:=other i;let m:=|D*prev i|;let b:=|D*prev j|;let s:=|z i|;let t:=|z j|;oriented D prev z now i/\(let J:=1/5+(1+old i i*m+old i j*b-s)*t/(2*b);J<=2233/500/\∀c∈Set.Icc (0:RR) 1,c*(203/250+J+53/100*s-c*m*t/b)<=7/2)
def shift(prev z:Pt)(i:F2):=D*sign (z i*z (other i)*(D*prev (other i)))/5
def previous(o:List (Observation 2)):Pt:=(o.getLast?.map Observation.regressor).getD 0
def fires(o:List (Observation 2))(z:Pt)(i:F2):=threshold<D/\trigger D (previous o) z (widths D (posterior (prior 2 D) o.dropLast)) (widths D (posterior (prior 2 D) o)) i
def already(o:List (Observation 2)):=∃j:Fin o.length,∃i,fires D (o.take j.val) (o.get j).regressor i
def corrected:Pol 2:=fromRule λo z=>let F:=posterior (prior 2 D) o;if populated F then λi=>coefficients F z i-if ¬already D o/\fires D o z i then shift D (previous o) z i else 0 else 0
def differences(K:Pol 2)(A:Pl 2)(w:No 2):Set (NN×F2):={p|let h:=path K A w 0 p.1;K h p.2≠coefficients (rowsAt (prior 2 D) K h) (lastState h) p.2}
structure Strip where
 normal:Pt
 lo:RR
 hi:RR
def blank:Strip:=⟨0,0,0⟩
def seen(x:Pt)(y:RR):Strip:=⟨x,y-1,y+1⟩
def inside(s:Strip)(a:Pt):=s.lo<=dot a s.normal/\dot a s.normal<=s.hi
structure File where
 lo:Pt
 hi:Pt
 first:Strip
 second:Strip
 third:Strip
def readFile(f:File):Set Pt:={a|(∀i,f.lo i<=a i/\a i<=f.hi i)/\inside f.first a/\inside f.second a/\inside f.third a}
abbrev Files:=F2->File
def readRows(f:Files):Rs 2:=λi=>readFile (f i)
def initialFiles:Files:=λ_=>⟨λ_=>-D,λ_=>D,blank,blank,blank⟩
inductive Phase|waiting|delayed|centering|correctedOnce deriving DecidableEq
structure Memory where
 files:Files
 z:Pt
 u:Pt
 G:F2->Pt
 phase:Phase
def fresh(z:Pt):Memory:=⟨initialFiles D,z,0,0,.waiting⟩
def centering(f:Files)(z:Pt):Memory:=⟨f,z,onRows (readRows f) predict z,0,.centering⟩
def recordStep(m:Memory)(v:Pt):Memory:=let next:Files:=λi=>let f:=m.files i;let y:=v i-m.u i;let I:=evals (readFile f) m.z;let s:Strip:=⟨m.z,max (sInf I) (y-1),min (sSup I) (y+1)⟩;⟨f.lo,f.hi,s,f.first,f.second⟩;centering next v
abbrev Step:=Memory->Pt->Memory
def memory(step:Step)(h:List Pt):=(h.drop 1).foldl step (fresh D 0)
def online(step:Step):Pol 2:=λh=>(memory D step h).u
def retained(step:Step):=∀(A:Pl 2)(w:No 2),fits (prior 2 D) A->legal w->∀t,let m:=memory D step (path (online D step) A w 0 t);fits (readRows m.files) A
def beforeSmall(m:Memory)(v:Pt):Files:=λi=>let S:=readFile (m.files i);⟨λj=>sInf (evals S (axis j)),λj=>sSup (evals S (axis j)),seen m.z (v i-m.u i),(m.files i).first,blank⟩
def smallStep(m:Memory)(v:Pt):Memory:=let f:=beforeSmall m v;let act:=onRows (readRows f) coefficients v;let test:=λi=>threshold<D/\m.phase≠.correctedOnce/\trigger D m.z v (widths D (readRows m.files)) (widths D (readRows f)) i;let u:=λi=>act i-if test i then shift D m.z v i else 0;⟨f,v,u,0,if∃i,test i then .correctedOnce else m.phase⟩
def single(Z v:Pt):Rs 2:=update (prior 2 1) Z v
def oneNorm(v:Pt):=|v 0|+|v 1|
def balance(Z:Pt):=abs (|Z 0|-|Z 1|)
def dominant(Z:Pt):F2:=if|Z 1|<=|Z 0| then 0 else 1
def clip(v:RR):=max (-1) (min 1 v)
def waitTest(Z v:Pt):=‖v‖<=1+(1/D)/2\/oneNorm v<=2\/(‖Z‖<=1/\oneNorm v<=2+2*D)
def nowTest(Z v:Pt):=2+2*D<oneNorm v\/(2<‖Z‖/\balance Z<1/\‖v‖<=oneNorm Z-1)
def gain(Z v:Pt):RR:=let j:=dominant Z;let δ:=balance Z;if 1<‖Z‖/\1<=δ then clip (v j/Z j)else if 1<‖Z‖/\‖Z‖<=2/\δ<1/\0<(v 0/Z 0)*(v 1/Z 1)then clip (v j/Z j*max (1-(1-δ)/min |v 0| |v 1|) 0)else 0
def translation(Z v:Pt):F2->Pt:=let j:=dominant Z;let l:=gain Z v;if l=0 then 0 else λi k=>if k=j then l*v i/v j else 0
def lastTwo(m:Memory)(v:Pt):Files:=λi=>⟨λ_=>-D,λ_=>D,seen m.z (v i-m.u i),(m.files i).first,blank⟩
def selectFiles(m:Memory)(v:Pt)(force:Bool):Files:=λi=>if force=true\/rad (evals (single (D•m.z) v i) v)<=2+2*D then⟨λj=>D*(m.G i j-1),λj=>D*(m.G i j+1),seen m.z (v i-m.u i),blank,blank⟩else lastTwo D m v i
def mediumStep(m:Memory)(v:Pt):Memory:=if m.phase=.centering then if ‖v‖<=1 then fresh D v else recordStep m v else if waitTest D (D•m.z) v then⟨lastTwo D m v,v,0,0,.waiting⟩else centering (selectFiles D m v false) v
def largeStep(m:Memory)(v:Pt):Memory:=let Z:=D•m.z;if ‖v‖<=1 then fresh D v else if m.phase=.centering then recordStep m v else if m.phase=.delayed then centering (selectFiles D m v false) v else if nowTest D Z v then centering (selectFiles D m v true) v else⟨lastTwo D m v,v,(-D*gain Z v)•v,translation Z v,.delayed⟩
def boundedStep:Step:=if D<=4/3 then smallStep D else if D<2 then mediumStep D else largeStep D
end

namespace Target
macro "thm " n:ident ":" t:term : command => `(theorem $n : $t := sorry)
thm plane:0<threshold/\cubic threshold=0/\(∀d:RR,0<d->cubic d=0->d=threshold)/\∀D,0<=D->V 2 3 D=ofReal (P D)/\gamma 2 D=ofReal (P D)/\(∃K:Pol 2,K [0]=0/\through D K 3=V 2 3 D/\peak D K=gamma 2 D)/\peak D (functional 2 D)=ofReal (passivePeak D)/\(peak D (coefficient 2 D)=ofReal (P D)↔D<=threshold)/\(threshold<D->ofReal (P D)<peak D (coefficient 2 D))
thm firstActions:∀D,0<=D->∀u:Pt,((∃K:Pol 2,K [0]=u/\through D K 3=V 2 3 D)↔allowedFirst D u)/\((∃K:Pol 2,K [0]=u/\peak D K=gamma 2 D)↔allowedFirst D u)
thm planeAttack:∀D,0<=D->∀K:Pol 2,∃(A:Pl 2) (w:No 2) (t:NN),fits (prior 2 D) A/\legal w/\t<=3/\P D<=‖state K A w 0 t‖/\(¬allowedFirst D (K [0])->P D<‖state K A w 0 t‖)
thm start:∀D,0<D->D<1/2->∀u:Pt,allowedFirst D u->let K:Pol 2:=fromRule λo x=>if o=[]then u else onRows (posterior (prior 2 D) o) coefficients x;through D K 3=ofReal (P D)/\peak D K=ofReal (P D)
thm storage:∀D,0<=D->let K:=online D (boundedStep D);K [0]=0/\retained D (boundedStep D)/\through D K 3=V 2 3 D/\peak D K=gamma 2 D/\peak D K=ofReal (P D)/\retained D recordStep/\peak D (online D recordStep)=ofReal (passivePeak D)
thm branches:∀D,0<=D->let works:=λr=>retained D r/\peak D (online D r)=ofReal (P D);(D<=4/3->works (smallStep D))/\(4/3<=D/\D<=2->works (mediumStep D))/\(2<=D->works (largeStep D))
