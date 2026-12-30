module
public import Mathlib.Computability.Partrec
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Topology.MetricSpace.Closeds
/-! The 145 thm declarations are Challenge stubs. See Statement.lean for the documented definitions. -/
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
def block(d x:NN->Vec n)(R:NN->RR)(j:NN):Pl (n-j+1):=Matrix.of λi c=>if c.val=0 then(if i.val=0 then R (j+1)else 0)-dot (d (j+i.val)) (x j)else dot (d (j+i.val)) (x (j+c.val))/R (j+c.val)
def respects(d x:NN->Vec n)(R:NN->RR):=(∀i≤n,0<R (i+1)/\‖d i‖<=D/\|R (i+1)-dot (d i) (x i)|<=1)/\(∀i,1<=i->i<=n->‖x i‖<=R i)/\∀i≤n,∀j< i,|dot (d i) (x j)|<=1
def ready(x:NN->Vec n)(s:NN):=∀d:Vec n,‖d‖<=D->(∀j<s,|dot d (x j)|<=1)->|dot d (x s)|<=D/(4*(n:RR)^(n-1))
def switchAt(K:Pol n)(s:NN):Pol n:=fromRule λo z=>if o.length<s then K (o.map Observation.regressor++[z])else onRows (posterior (prior n D) o) predict z
def sqFrob:=∑i,∑j,(A i j)^2
def projects:=fits F A/\∀B,fits F B->sqFrob A<=sqFrob B
def leastMatrix:Pl n:=if h:∃A,projects F A then Classical.choose h else 0
def leastEnergy(n:NN)(D:RR):Pol n:=fromRule λo x=>-(leastMatrix (posterior (prior n D) o)*ᵥ x)
def bTerm(a:RR)(k:NN):=if k=0 then(1:RR)else(a/Real.sqrt k)^k
def budget(n:NN)(a:RR):=∑k∈Finset.range (n+1),(2*(k:RR)+1)*bTerm a k
inductive Decision(α:Type)|close|fail|branch (left right:α)
def verifyTree{α:Type} (step:α->Decision α):NN->α->Bool
|0,c=>match step c with
 |.close=>true
 |_=>false
|k+1,c=>match step c with
 |.close=>true
 |.fail=>false
 |.branch l r=>verifyTree step k l&&verifyTree step k r
def conserves{α:Type}(step:α->Decision α)(bad:α->Prop):=∀c,bad c->match step c with
 |.close=>False
 |.fail=>True
 |.branch l r=>bad l\/bad r
def frontier{α:Type} (step:α->Decision α):NN->NN->α->Option (List (NN×α))
|0,k,c=>some [(k,c)]
|b+1,k,c=>match step c with
 |.close=>some []
 |.fail=>none
 |.branch l r=>match k with
  |0=>none
  |t+1=>do
    let u←frontier step b t l;let v←frontier step b t r
    return u++v
structure ZI where
 lo:ZZ
 hi:ZZ deriving DecidableEq
def roundUp(x d:ZZ):=-((-x)/d)
scoped notation "up"=>roundUp
def negI(x:ZI):ZI:=⟨-x.hi,-x.lo⟩
def absI(x:ZI):ZI:=⟨max 0 (max x.lo (-x.hi)),max (-x.lo) x.hi⟩
def minusI(x y:ZI):ZI:=⟨x.lo-y.hi,x.hi-y.lo⟩
def signedI(pos:Bool)(x:ZI):=if pos then x else negI x
def capI(x:ZI)(c:ZZ):ZI:=⟨x.lo,min x.hi c⟩
def raiseI(x:ZI)(c:ZZ):ZI:=⟨max x.lo c,x.hi⟩
def ordered(x:ZI):=decide (x.lo<=x.hi)
def unitI(N:ZZ):ZI:=⟨0,N⟩
abbrev Cell(n:NN):=Fin n->ZI
def holdsI(N:ZZ)(i:ZI)(x:RR):=(i.lo:RR)<=N*x/\N*x<=(i.hi:RR)
def inCell(N:ZZ)(c:Cell n)(x:Vec n):=∀i,holdsI N (c i) (x i)
def subcell(u c:Cell n):=∀i,(u i).lo<=(c i).lo/\(c i).lo<=(c i).hi/\(c i).hi<=(u i).hi
def pivotI(w:Fin (n+1)->ZZ)(c:Cell (n+1)):=let width:=λi=>w i*((c i).hi-(c i).lo);(List.finRange (n+1)).foldl (λi j=>if width i<width j then j else i) 0
def bisectI(w:Fin (n+1)->ZZ)(c:Cell (n+1)):Decision (Cell (n+1)):=let i:=pivotI w c;let m:=((c i).lo+(c i).hi)/2;if(c i).lo<m/\m<(c i).hi then .branch (Function.update c i ⟨(c i).lo,m⟩) (Function.update c i ⟨m,(c i).hi⟩)else .fail
def posBit(j k:NN):=(j/2^k) % 2==0
structure Ray where
 x:ZI
 y:ZI
 pos:Bool deriving DecidableEq
def minNormI(p:Ray)(m:ZZ):Ray:=⟨if p.y.hi<m then raiseI p.x m else p.x,if p.x.hi<m then raiseI p.y m else p.y,p.pos⟩
def minSumI(p:Ray)(m:ZZ):Ray:=⟨raiseI p.x (m-p.y.hi),raiseI p.y (m-p.x.hi),p.pos⟩
def rayOK(p:Ray):=ordered p.x&&ordered p.y
def narrowI(N:ZZ)(v a w b:ZI)(pos:Bool)(r:ZZ):ZI:=let t:=if pos/\0<a.hi then raiseI v ((w.lo*b.lo-N*r)/a.hi)else v;let k:=if pos then w.hi*b.hi else-(w.lo*b.lo);if 0<a.lo then capI t (up (N*r+k) a.lo)else t
def contractI(N:ZZ)(p:Ray)(a b:ZI)(r:ZZ):Option (Ray×ZI×ZI):=do
 let x:=narrowI N p.x a p.y b p.pos r;guard (ordered x);let y:=narrowI N p.y b x a p.pos r;guard (ordered y);let c:=narrowI N a x b y p.pos r;guard (ordered c);let d:=narrowI N b y c x p.pos r;guard (ordered d)
 return(⟨x,y,p.pos⟩,c,d)
def projectionI(N:ZZ)(a b:ZI)(p:Ray)(limit:ZZ):ZI:=let i:ZI:=⟨a.lo*p.x.lo,a.hi*p.x.hi⟩;let j:ZI:=⟨b.lo*p.y.lo,b.hi*p.y.hi⟩;let e:=absI (minusI i (signedI p.pos j));⟨e.lo/N,min limit (up e.hi N)⟩
def crossI(divisor:ZZ)(v z:Ray):=let times:=λi j:ZI=>ZI.mk (i.lo*j.lo/divisor) (up (i.hi*j.hi) divisor);minusI (signedI z.pos (times v.x z.y)) (signedI v.pos (times v.y z.x))
def tightenI(extra:ZZ)(v z:Ray)(a b:ZI)(r g:ZZ)(det:ZI):ZI:=let cap:=(absI det).hi;let cap:=if 0<a.lo then min cap (up (extra*(v.y.hi*g+z.y.hi*r)) a.lo)else cap;let cap:=if 0<b.lo then min cap (up (extra*(v.x.hi*g+z.x.hi*r)) b.lo)else cap;⟨max det.lo (-cap),min det.hi cap⟩
def slabBound(N extra:ZZ)(v z:Ray)(det m A B:ZZ):ZZ:=let boxMax:=up (A*v.x.hi+B*v.y.hi) N;let c:=if 0<z.x.lo then min boxMax (up (m*v.x.hi*extra+B*det) (extra*z.x.lo))else boxMax;if 0<z.y.lo then min c (up (m*v.y.hi*extra+A*det) (extra*z.y.lo))else c
def axisCut(fine:Bool)(extra base:ZZ)(best x den c:ZI)(e other:ZZ)(det:ZI):ZI:=let l:=c.lo+e;let h:=c.hi+e;let p:=l*(if 0<=l then x.lo else x.hi)*extra+other*det.lo;let q:=h*(if 0<=h then x.hi else x.lo)*extra+other*det.hi;if 0<den.lo then⟨min best.lo (p/(extra*if 0<=p then den.hi else den.lo)),min best.hi (up q (extra*if 0<=q then den.lo else den.hi))⟩else if fine\/0<den.hi then⟨min best.lo (if p<0 then base else 0),best.hi⟩else best
def measuredI(fine:Bool)(N:ZZ)(v z:Ray)(det c:ZI)(A B e:ZZ):ZI:=let unit:=if fine then N else 1;let init:ZI:=⟨(A*v.x.lo+B*v.y.lo)/N,up (A*v.x.hi+B*v.y.hi) N⟩;let base:=if fine then-init.hi else-50*N;let u:=axisCut fine unit base init v.x z.x c e B det;let t:=axisCut fine unit base u v.y z.y (signedI (v.pos==z.pos) c) e A det;⟨max base t.lo,if fine then t.hi else max base t.hi⟩
structure BoundsI where
 r:ZZ
 s:ZZ
 half:ZZ
 bias:ZZ
 pairSum:ZZ
def fromSlabI(fine:Bool)(N:ZZ)(v z:Ray)(det:ZI)(c d:ZI)(a b g:ZZ):BoundsI:=let f:=measuredI fine N v z det;let pos:=f c N N N;let neg:=f (negI c) N N N;let u:=(f c (N-a) (N-b) (N-g)).hi;let l:=(f (negI c) (N-a) (N-b) (N-g)).hi;⟨up (pos.hi+neg.hi) 2,up ((f d N N N).hi+(f (negI d) N N N).hi) 2,up (max (u+neg.hi) (l+pos.hi)) 2,max (u+up (neg.hi-pos.lo) 2) (l+up (pos.hi-neg.lo) 2),u+l⟩
def mScale:ZZ:=1000000
def mixRoot(i:Fin 12):Cell 6:=let z:=unitI (if i.val/4=2 then mScale else 6*mScale);let v:=unitI (mScale+2*z.hi);![z,z,v,v,unitI mScale,unitI mScale]
def mixPass(a b:ZI)(F G r q:ZZ)(g:ZI):Bool:=let N:=mScale;let axial:=if 0<b.lo then let c:=F-2*g.lo+up (2*(N-b.lo)*(b.lo+g.hi)) b.lo;decide (c*(if 0<=c then a.hi else a.lo)<=(N-b.hi)*(q+2*(N-g.hi)))else false;decide (a.hi*(F-r)+b.hi*G<=2*N*N+q*(2*N-a.hi-b.hi))||axial
def mixContract(i:Fin 12)(c:Cell 6):Option (Cell 6):=do
 let N:=mScale;let mode:=i.val/4;let z:Ray:=⟨c 0,c 1,posBit i.val 1⟩;let v:Ray:=⟨c 2,c 3,posBit i.val 0⟩;let z:=if mode=2 then z else minNormI z N;let v:=if mode=2 then minSumI v (14*N/3)else minSumI (minNormI v (5*N/4)) (2*N);guard (rayOK z&&rayOK v);let q:=if mode=2 then max (N/2) (2*N*N/(v.x.hi+v.y.hi-2*N))else N/2;let (z,a,b)←contractI N z (c 4) (c 5) N;let (v,a,b)←contractI N v a b (3*N/4);let g:=projectionI N a b z N;let r:=projectionI N a b v (3*N/4);guard (g.lo<=N/\r.lo<=3*N/4);let vmax:=N+up ((N-a.lo)*z.x.hi+(N-b.lo)*z.y.hi) N-g.lo;let v:Ray:=⟨capI v.x vmax,capI v.y (N+z.x.hi+z.y.hi),v.pos⟩;guard (rayOK v);let raw:=tightenI N v z a b r.hi g.hi (crossI 1 v z);guard (ordered raw);let det:=absI raw;let B:=fromSlabI true N v z det v.x v.y a.lo b.lo g.lo;let G:=slabBound N N v z det.hi N N N;let R:=min G B.r;guard (mode≠1\/14*N<=3*R);let q:=max q r.lo;let q:=if mode=1 then max q (2*N*N/(R-2*N))else q;let F:=min (R-r.lo) (slabBound N N v z det.hi (N-g.lo/2) (N-a.lo/2) (N-b.lo/2));let pass:=λf u=>mixPass a b f u r.lo q g;guard (!pass F G);let G:=min G B.s;guard (!pass F G);guard (0<=B.pairSum);let F:=min F B.half;guard (!pass F G);guard (mode≠0\/pass (min F B.bias) G=false)
 return ![z.x,z.y,v.x,v.y,a,b]
def mixNode(i:Fin 12)(c:Cell 6):Decision (Cell 6):=match mixContract i c with
|none=>.close
|some b=>bisectI ![4,4,3,3,8,8] b
def tScale:ZZ:=1048576
def termRoot(i:Fin 32):Cell 9:=let N:=tScale;let d:=i.val/8;let z:=unitI (if d=0 then N else if d=2 then up (12*N) 5 else 2*N);let q:ZI:=if d=3 then⟨N/4,N/2⟩else⟨N/2,3*N/4⟩;let v:=unitI (N+2*z.hi);let x:=unitI (2*v.hi+q.hi);![z,z,v,v,x,x,unitI N,unitI N,q]
def directedI(f:ZZ)(num den:ZI)(det cap low:ZZ)(pos:Bool):ZZ:=let j:=signedI (decide (0<=den.hi)) den;let m:=signedI (!pos) (signedI (decide (0<=den.hi)) num);if j.lo<=0\/m.lo<0 then f else let s:=det*cap-low*(if 0<=low then m.lo else m.hi);max (-50*tScale) (min f (up s (if 0<=s then j.lo else j.hi)))
def axesI(f:ZZ)(x v:Ray)(det A B low:ZZ)(pos:Bool):=let g:=directedI f x.x v.x det B low pos;directedI g (signedI (x.pos==v.pos) x.y) v.y det A low pos
def olderI(x z:Ray)(det w g A B start:ZZ)(paired:Bool):ZZ:=let u:=x.x.hi+x.y.hi;let p:=if paired then up (A*x.x.hi+B*x.y.hi) tScale else u;let l:=w-tScale+g;let sum:=λs=>axesI p x z det A B (l+if paired then g/2 else 0) s+axesI u x z det tScale tScale l (!s);min start (if paired then max (sum true) (sum false)else sum true)
def limitRay(v:Ray)(m:ZZ):Ray:=⟨capI v.x m,capI v.y m,v.pos⟩
def termStart(mode:NN)(z v:Ray)(q:ZI):Option (Ray×Ray×ZI):=do
 let N:=tScale
 if mode=2 then
  let lo:=max z.x.lo z.y.lo;let hi:=max z.x.hi z.y.hi;guard (0<hi);let q:=if 0<lo then raiseI q (2*N-up (3*N*N) lo)else q;let q:=raiseI q (N*N/hi);guard (ordered q);let z:=minNormI (limitRay z (up (3*N*N) (2*N-q.hi))) (N*N/q.hi);let v:=minNormI v N;guard (rayOK z&&rayOK v)
  return(z,v,q)
 else
  let bound:=if mode=1 then 2*N else 2*N+2*N*N/q.hi;let z:=if mode=1 then minNormI (limitRay z (up (N*N) q.lo)) N else z;guard (rayOK z&&decide (bound<=v.x.hi+v.y.hi));let lo:=max z.x.lo z.y.lo;let q:=if mode=1 then(if 0<lo then capI q (up (N*N) lo)else q)
   else raiseI q (2*N*N/(v.x.hi+v.y.hi-2*N))
  let v:=minNormI (minSumI v bound) (N+q.lo/2);let q:=capI q (2*(max v.x.hi v.y.hi-N));guard (rayOK v&&ordered q)
  return(z,v,q)
def termPass(a b:ZI)(q s F G:ZZ):=let N:=tScale;decide (2*F<s\/G<0\/a.hi*(2*F-3*s)+2*b.hi*G<=2*(q*(2*N*N+(2*N-a.hi-b.hi)*q)/N))
def reverseCuts(z v x:Ray)(a b q:ZI)(s F G q2 h m:ZZ):Option (Cell 9):=do
 let N:=tScale;let ρ:=q.lo*q.lo/N;let C:=2*(q.lo+ρ)*N;let f:=F+ρ-3*s/2;let l:=G+ρ;let a:=if 0<f then raiseI a ((C-b.hi*l)/f)else a;let b:=raiseI b ((C-a.hi*max 0 f)/l);let top:=if 0<a.lo then min q2 (up (2*(a.hi*(F+ρ)+b.hi*l-C)) (3*a.lo))else q2
 guard (0<=top);let (x,a,b)←contractI N x a b top;let (v,a,b)←contractI N v a b h;let (z,a,b)←contractI N z a b m
 return ![z.x,z.y,v.x,v.y,x.x,x.y,a,b,q]
def termContract(i:Fin 32)(c:Cell 9):Option (Cell 9):=do
 let N:=tScale;let d:=i.val/8;let (z,v,q)←termStart d ⟨c 0,c 1,posBit i.val 2⟩ ⟨c 2,c 3,posBit i.val 1⟩ (c 8);let x:=minNormI ⟨c 4,c 5,posBit i.val 0⟩ q.lo;guard (rayOK x);let q2:=up (q.hi*q.hi) N;let (z,a,b)←contractI N z (c 6) (c 7) N;let (v,a,b)←contractI N v a b q.hi;let (x,a,b)←contractI N x a b q2;let A:=N-a.lo/2;let B:=N-b.lo/2;let g:=(projectionI N a b z N).lo;guard (g<=N);let top:=N+z.x.hi+z.y.hi;let bound:=if d=2 then N+up (A*z.x.hi+B*z.y.hi) N-3*g/2
  else N+up ((N-a.lo)*z.x.hi+(N-b.lo)*z.y.hi) N-g
 let v:Ray:=⟨capI v.x bound,capI v.y top,v.pos⟩;guard (rayOK v);let m:=min N (up (top-v.x.lo) 2);let n₂:=min N (up (top-v.y.lo) 2);let r:=(projectionI N a b v q.hi).lo;guard (g<=m/\0<=n₂/\r<=q.hi);let vz:=tightenI 1 v z a b q.hi m (crossI N v z);guard (ordered vz);let det:=absI vz;let mr:=m-g/2;let R:=slabBound N 1 v z det.hi m N N;let L:=slabBound N 1 v z det.hi n₂ N N;let P₀:=slabBound N 1 v z det.hi mr A B;let one:=fromSlabI false N v z det v.x v.y a.lo b.lo g;guard (d=2\/0<=one.pairSum);let R:=if d=2 then olderI v z det.hi v.x.lo g N N R false else min R one.r;let L:=if d=2 then olderI v z det.hi v.y.lo 0 N N L false else min L one.s;let P₁:=if d=2 then olderI v z det.hi v.x.lo g A B P₀ true else min P₀ one.half;let xx:=if d=2 then x.x else capI x.x (q.hi-r+one.bias);let x:Ray:=⟨capI xx (min (P₁+q.hi-3*r/2) (R+q.hi-2*r)),capI x.y (L+q.hi),x.pos⟩;guard (rayOK x);let h:=min q.hi (up (R+q.hi-x.x.lo) 2);let j:=min q.hi (up (L+q.hi-x.y.lo) 2);let s:=(projectionI N a b x q2).lo;guard (r<=h/\0<=j/\s<=q2);let xz:=tightenI 1 x z a b q2 m (crossI N x z);let xv:=tightenI 1 x v a b q2 h (crossI N x v);guard (ordered xz&&ordered xv);let e:=absI xz;let y:=(absI xv).hi;let hr:=h-r/2;let p:=slabBound N 1 x z e.hi mr A B;let u:=slabBound N 1 x z e.hi m N N;let l:=slabBound N 1 x z e.hi n₂ N N;let F:=min p (slabBound N 1 x v y hr A B);let G:=min l (slabBound N 1 x v y j N N);let ok:=termPass a b q.lo s;guard (!ok F G);let two:=fromSlabI false N x z e v.x v.y a.lo b.lo g;let p:=if d=2 then olderI x z e.hi v.x.lo g A B p true else min p two.half;let u:=if d=2 then olderI x z e.hi v.x.lo g N N u false else min u two.r;let l:=if d=2 then olderI x z e.hi v.y.lo 0 N N l false else min l two.s;let both:=λf h₀ m₀=>if 0<det.lo then min f (up (e.hi*h₀+y*m₀) det.lo)else f
 let F:=both (min F p) hr mr;let G:=both (min G l) j n₂;guard (!ok F G);let line:=λf cap c₁ c₂ low pos=>directedI (axesI f x v y c₁ c₂ low pos) xz vz y cap low pos
 let second:=line l n₂ N N (x.y.lo-q.hi);let G:=min G (second true+second false);guard (!ok F G);let first:=λpos=>line p mr A B (x.x.lo-q.hi+3*r/2) pos+line u m N N (x.x.lo-q.hi+r) (!pos)
 let F:=min F (max (first true) (first false));guard (!ok F G);reverseCuts z v x a b q s F G q2 h m
def termNode(i:Fin 32)(c:Cell 9):Decision (Cell 9):=match termContract i c with
|none=>.close
|some b=>bisectI ![3,3,5,5,5,5,6,6,12] b
def cross(v z:Pt):=v 0*z 1-v 1*z 0
def sliced(z:Pt)(C A B e:RR):Set Pt:={f | |f 0|<=A/\|f 1|<=B/\|dot f z-C|<=e}
def supportAt(L z:Pt)(C A B e:RR):=sSup (evals (sliced z C A B e) L)
def axisSupport(L z:Pt)(C e otherCap bound:RR)(i:F2):RR:=if z i=0 then bound else min bound ((C*L i*sign (z i)+e*|L i|+otherCap*|cross L z|)/|z i|)
def planePair(a b:RR):Pt:=![a,-b]
def onRay(pos:Bool)(v:Pt):=let u:Pt:=![|v 0|,if pos then|v 1| else-|v 1|];v=u\/v=-u
def measuredRad(L z:Pt)(v:RR):=(supportAt L z v 1 1 1+supportAt L z (-v) 1 1 1)/2
def halfBound(L z:Pt)(v a b g:RR):=let u:=λc=>supportAt L z c (1-a) (1-b) (1-g);let h:=λc=>supportAt L z c 1 1 1;max (u v+h (-v)) (u (-v)+h v)/2
def biasBound(L z:Pt)(v a b g:RR):=let u:=λc=>supportAt L z c (1-a) (1-b) (1-g);let h:=λc=>supportAt L z c 1 1 1;max (u v+(h (-v)-h v)/2) (u (-v)+(h v-h (-v))/2)
structure Mix where
 z:Pt
 v:Pt
 a:RR
 b:RR
 q:RR
 F:RR
 G:RR
def mixCoords(p:Mix):Vec 6:=![|p.z 0|,|p.z 1|,|p.v 0|,|p.v 1|,p.a,p.b]
def mixDomain(d:NN)(p:Mix):=let a:=p.a;let b:=p.b;let g:=|dot (planePair a b) p.z|;let r:=|dot (planePair a b) p.v|;let v:=|p.v 0|;let w:=|p.v 1|;let R:=measuredRad p.v p.z v;let S:=measuredRad p.v p.z w;let T:=2+2/p.q;let M:=‖p.z‖;let large:=1<=M/\M<=6/\5/4<=‖p.v‖/\2<=v+w;p.a∈Set.Icc (0:RR) 1/\p.b∈Set.Icc (0:RR) 1/\p.q∈Set.Icc (1/2:RR) (3/4)/\g<=1/\r<=p.q/\0<=p.F/\0<=p.G/\v<=1+(1-a)*|p.z 0|+(1-b)*|p.z 1|-g/\w<=1+oneNorm p.z/\p.F<=R-r/\p.F<=halfBound p.v p.z v a b g/\p.F<=supportAt p.v p.z 0 (1-a/2) (1-b/2) (1-g/2)/\p.G<=S/\S<=supportAt p.v p.z 0 1 1 1/\((d=0/\large/\p.F<=biasBound p.v p.z v a b g)\/(d=1/\large/\T<=R)\/(d=2/\M<=1/\T<=v+w))
def mixGoal(p:Mix):=let r:=|dot (planePair p.a p.b) p.v|;p.a*(p.F-r)+p.b*p.G<=2+(2-p.a-p.b)*p.q
def mixSign(i:Fin 12)(p:Mix):=onRay (posBit i.val 1) p.z/\onRay (posBit i.val 0) p.v
def mixBad(i:Fin 12)(p:Mix)(c:Cell 6):=subcell (mixRoot i) c/\inCell mScale c (mixCoords p)/\mixSign i p/\mixDomain (i.val/4) p/\¬mixGoal p
def subsetRows(F G:Rs 2):=∀i,F i⊆G i
def dev(F:Rs 2)(i:F2)(f L:Pt):=dot f L-mid (evals (F i) L)
def centeredCut(F:Rs 2)(L v:Pt)(e:RR):Rs 2:=λi=>{f∈F i | |dev F i f L-v i|<=e}
def pairIn(S:Set Pt)(p d:Pt):=p+d∈S/\p-d∈S
def selected(z v:Pt)(F:Rs 2):=good 1 F/\subsetRows F (single z v)/\∀i,rad (evals (single z v i) v)<=2+2*D->F i=single z v i
def atSwitch(z v x p l:Pt)(a b:RR)(F:Rs 2):=4/3<=D/\D<=2/\‖z‖<=6/\¬waitTest D z v/\selected D z v F/\0<=a/\0<=b/\(let U:=centeredCut F v (D⁻¹•x) (1/D);pairIn (U 0) p (planePair a b)/\l∈U 1)
def switchPoint(z v p l:Pt)(a b:RR)(F:Rs 2):Mix:=⟨z,v,a,b,1/D,|dev F 0 p v|,|dev F 1 l v|⟩
structure Later where
 z:Pt
 v:Pt
 x:Pt
 q:RR
 a:RR
 b:RR
 start:Rs 2
 active:Rs 2
 next:Rs 2
 p:Pt
 l:Pt
 u:Pt
 k:Pt
end
namespace Later
variable (h:Later)
def dir:=planePair h.a h.b
def g:=|dot h.dir h.z|
def r:=|dot h.dir h.v|
def s:=|dot h.dir h.x|
def F:=|dot (h.p-h.u) h.x|/2
def G:=|dot (h.l-h.k) h.x|/2
end Later
def opposite(S:Set Pt)(x p u:Pt):=u∈S/\dot u x=if mid (evals S x)<=dot p x then sInf (evals S x)else sSup (evals S x)
def termDomain(d:NN)(h:Later):=let M:=‖h.z‖;let q:=h.q;let first:=1+q/2<=‖h.v‖;let long:=2+2/q<=oneNorm h.v;let medium:=1/2<=q/\q<=3/4;((d=0/\medium/\M<=1/\long/\first)\/(d=1/\medium/\1<=M/\M<=1/q/\2<=oneNorm h.v/\first)\/(d=2/\medium/\1/q<=M/\M<=3/(2-q)/\1<=‖h.v‖)\/(d=3/\1/4<=q/\q<=1/2/\M<=2/\long/\first))/\q<=‖h.x‖/\0<=h.a/\0<=h.b/\good 1 h.start/\good 1 h.active/\good 1 h.next/\subsetRows h.active (centeredCut h.start h.z h.v 1)/\subsetRows h.next (centeredCut h.active h.v h.x q)/\(d≠2->h.start=prior 2 1/\h.active=single h.z h.v)/\pairIn (h.next 0) h.p h.dir/\h.l∈h.next 1/\h.s<=q^2/\opposite (h.next 0) h.x h.p h.u/\opposite (h.next 1) h.x h.l h.k
def termGoal(h:Later):=h.a*(h.F-3*h.s/2)+h.b*h.G<=h.q*(2+(2-h.a-h.b)*h.q)
def lastSurvival(h:Later)(y:Pt):=let U:=centeredCut h.next h.x (h.q^2•y) (h.q^2);pairIn (U 0) h.p h.dir/\h.l∈U 1
inductive Family|first|second|star deriving DecidableEq
def Family.row:Family->F2|.second=>1|_=>0
def difference(h:Later)(i:Family):Set Pt:=let S:=h.active i.row;{f | ∃u∈S,∃v∈S,(i=.star->u=h.p)/\(f=(2:RR)⁻¹•(u-v)\/f=(2:RR)⁻¹•(v-u))}
def widthZ(h:Later)(i:F2):=min 1 ((1+oneNorm h.z-|h.v i|)/2)
def radiusV(h:Later)(i:F2):=rad (evals (h.active i) h.v)
def widthV(h:Later)(i:F2):=min h.q ((h.q+radiusV h i-|h.x i|)/2)
def caps(h:Later)(i:Family):Pt:=if i=.star then ![1-h.a/2,1-h.b/2]else ![1,1]
def slabWidth(h:Later)(i:Family):=widthZ h i.row-if i=.star then h.g/2 else 0
def relaxed(h:Later)(i:Family):=sliced h.z 0 (caps h i 0) (caps h i 1) (slabWidth h i)
def capSupport(h:Later)(i:Family)(L:Pt):=sSup (evals (relaxed h i) L)
def axisDual(L z:Pt)(c:Pt)(low ε:RR):RR:=let cut:=λ(j:F2) (r:RR)=>if z j≠0/\ε*L j/z j<=0 then min r ((c (1-j)*|cross L z|-low*|L j|)/|z j|)else r;cut 1 (cut 0 (c 0*|L 0|+c 1*|L 1|))
def oldPair(h:Later)(i:Family)(L:Pt):RR:=let low:=|h.v i.row|-1+if i=.second then 0 else h.g;let sum:=λε=>axisDual L h.z (caps h i) (low+if i=.star then h.g/2 else 0) ε+axisDual L h.z ![1,1] low (-ε);max (sum 1) (sum (-1))
def rowBound(d:NN)(h:Later)(i:Family)(L:Pt):=if d=2 then oldPair h i L else if i=.star then halfBound L h.z |h.v 0| h.a h.b h.g else measuredRad L h.z |h.v i.row|
def beta(d:NN)(h:Later)(i:Family)(L:Pt):=min (capSupport h i L) (rowBound d h i L)
def pairedWitness(h:Later)(i:Family)(p u:Pt)(r F:RR):=let j:=i.row;let σ:=sign (h.x j);∃f∈h.active j,(∀a∈h.active j,σ*dot f h.v<=σ*dot a h.v)/\(let ω:=(σ/2)•(p-f);let ω':=(σ/2)•(u-f);ω∈difference h i/\ω'∈difference h (if j=0 then .first else .second)/\|h.x j|-h.q+3*r/2<=dot ω h.v/\|h.x j|-h.q+r<=dot ω' h.v/\F=|dot (ω-ω') h.x|)
def termCoords(h:Later):Vec 9:=![|h.z 0|,|h.z 1|,|h.v 0|,|h.v 1|,|h.x 0|,|h.x 1|,h.a,h.b,h.q]
def termSign(i:Fin 32)(h:Later):=onRay (posBit i.val 2) h.z/\onRay (posBit i.val 1) h.v/\onRay (posBit i.val 0) h.x
def termBad(i:Fin 32)(h:Later)(c:Cell 9):=subcell (termRoot i) c/\inCell tScale c (termCoords h)/\termSign i h/\termDomain (i.val/8) h/\¬termGoal h
def centerBlock(F:NN->Rs 2)(x:NN->Pt)(A:Pl 2):=(∀j≤2,fits (F j) A/\(∀i,IsCompact (F j i)/\Convex RR (F j i))/\‖x (j+1)-(A*ᵥ x j+predict (F j) (x j))‖<=1)/\∀j<2,∀i,F (j+1) i⊆update (F j) (x j) (x (j+1)-predict (F j) (x j)) i
def spanBound(F:Rs 2):=∀i j,rad (evals (F i) (axis j))<=D
def parallelBox(M:Pl 2)(F:Rs 2):=M.det≠0/\∀i,∃c,∀r∈F i,∃a∈box 2 1,r=c+a ᵥ*M
structure Book where
 F:Rs 2
 z:Pt
 u:Pt
 G:F2->Pt
 phase:Phase
def startBook(z:Pt):Book:=⟨prior 2 D,z,0,0,.waiting⟩
def switchedRows(H:Rs 2)(m:Book)(v:Pt)(force:Bool):Rs 2:=let B:=single (D•m.z) v;λi=>if force=true\/rad (evals (B i) v)<=2+2*D then(λf=>D•(m.G i+f)) '' B i else H i
def completeStep(large:Bool)(D:RR)(m:Book)(v:Pt):Book:=let H:=update m.F m.z (v-m.u);let Z:=D•m.z;let act:=λR=>Book.mk R v (onRows R predict v) 0 .centering;if(large=true\/m.phase=.centering)/\‖v‖<=1 then startBook D v else if m.phase=.centering then act H else if large=false then if waitTest D Z v then⟨H,v,0,0,.waiting⟩else act (switchedRows D H m v false)else if m.phase=.delayed then act (switchedRows D H m v false)else if nowTest D Z v then act (switchedRows D H m v true)else⟨H,v,(-D*gain Z v)•v,translation Z v,.delayed⟩
def completeBook(large:Bool)(D:RR)(h:List Pt):=(h.drop 1).foldl (completeStep large D) (startBook D 0)
def completePolicy(large:Bool)(D:RR):Pol 2:=λh=>(completeBook large D h).u
structure Run where
 large:Bool
 bounded:Bool
 D:RR
 A:Pl 2
 w:No 2
namespace Run
variable (r:Run)
def valid:=(if r.large then 2<=r.D else 4/3<=r.D/\r.D<=2)/\fits (prior 2 r.D) r.A/\legal r.w
def snapshot(h:List Pt):Book:=if r.bounded then let m:=memory r.D (if r.large then largeStep r.D else mediumStep r.D) h;⟨readRows m.files,m.z,m.u,m.G,m.phase⟩else completeBook r.large r.D h
def K:Pol 2:=λh=>(r.snapshot h).u
def atTime(j:NN):=r.snapshot (path r.K r.A r.w 0 j)
def x:=state r.K r.A r.w 0
def Z(j:NN):=r.D•r.x (j-1)
def switch(t:NN):=0<t/\(r.atTime (t-1)).phase≠.centering/\(r.atTime t).phase=.centering
def untilState(t l:NN):=r.switch t/\∀j,t<=j->j<l->(r.atTime j).phase=.centering
def hull(k l:NN):Rs 2:=λi=>convexHull RR (⋃ j∈Set.Icc k l,(r.atTime j).F i)
end Run
def frame(i:F2)(ε z:Pt):Pt:=![ε 0*z i,ε 1*z (other i)]
def signs(ε:Pt):=∀i,|ε i|=1
structure QI where
 lo:ℚ
 hi:ℚ deriving DecidableEq
abbrev QBox(n:NN):=Fin n->QI
def underBox(root c:QBox n):=∀i,(root i).lo<=(c i).lo/\(c i).lo<=(c i).hi/\(c i).hi<=(root i).hi
def inQ(c:QBox n)(x:Vec n):=∀i,((c i).lo:RR)<=x i/\x i<=((c i).hi:RR)
def qPivot(w:Fin (n+1)->ℚ)(c:QBox (n+1)):=let width:=λi=>w i*((c i).hi-(c i).lo);(List.finRange (n+1)).foldl (λi j=>if width i<width j then j else i) 0
def qSplit(w:Fin (n+1)->ℚ)(c:QBox (n+1)):Decision (QBox (n+1)):=let i:=qPivot w c;let m:=((c i).lo+(c i).hi)/2;if(c i).lo<m/\m<(c i).hi then .branch (Function.update c i ⟨(c i).lo,m⟩) (Function.update c i ⟨m,(c i).hi⟩)else .fail
def quadraticQ(x y a:ℚ):=let u:=if y=0 then a else min a (x/(2*y));u*(x-y*u)
def phiQ(x:ℚ):=1+x+(max 0 (x-1))^2/4
inductive HighClose|old|state|empty|large|small|corner|direct|signed deriving DecidableEq
def highRoot:QBox 4:=let D:ℚ:=4/3;let unit:QI:=⟨0,1⟩;let full:QI:=⟨0,1+2*D*(1+D)⟩;![unit,unit,full,full]
def highLeaf(c:QBox 4):Option HighClose:=Id.run do
 let D:ℚ:=4/3;let q:ℚ:=3/4;let T:=2+2*D;let C:=2+2*q;let P₀:=1+D*T;let ⟨f,F⟩:=c 0;let ⟨e,E⟩:=c 1;let ⟨s,S₀⟩:=c 2;let ⟨t,H₀⟩:=c 3
 if T<f*s+e*t then return some .old
 let S:=if 0<f then min S₀ ((T-e*t)/f)else S₀;let H:=if 0<e then min H₀ ((T-f*s)/e)else H₀;let h:=if 1<=2*e then 1/e-f else 0;let Z:=phiQ (D*h);let S:=if 1<=2*e then min S Z else
  if 1<=2*f then min S (phiQ (D*(2-f))+D*P₀*(1-2*e))else S
 if S<s\/H<t then return some .state
 let M:=if 1<=2*e then D*Z else D*P₀;let mut M:=if 0<f then min M ((P₀-s)/(2*f))else M;let N:=if 0<e then min (D*P₀) ((P₀-s)/(2*e))else D*P₀
 if 1<=2*e/\1<s then
  for _ in[0:2] do
   if M<=0 then return some .empty
   let z:=h-(s-1)/M
   if z<0 then return some .empty
   if z<q then M:=min M (D+D*D*z)
 let N:=if 1<2*e then min N ((1+M-s)/(2*e-1))else N
 if M<0\/N<0 then return some .empty
 if 1<=2*f/\1<=3*e/\2*e<1 then
  let x:=D*(1/e-f)
  if x<=3/\phiQ x<s/\1+(1-f)*M+(1/2-e)*N<s then
   M:=min M (D*phiQ (D*(1/(2*e)-f)))
 M:=max M (1/1000000) let N:=max N (1/1000000);let j:=max 0 (max (s-1+min 0 ((2*f-1)*M)) (t-1-M));let j:=if 1<=2*f then max j ((s-1+(2*f-1)*(t-1))/(2*f))else j
 if N<j then return some .empty
 let u:=min q (max 0 (j-D)/D^2);let z:=M-min (u*j) (u*M/(1+u));let rate:=min (s/M) (t/N);let w:=min q (max 0 (t-1)/D);let L:=max (max 0 (rate*(t-1))) (max (s*(s+t-2-2*(1-e)*N)/(2*M)) (min (t*w) (s*w/(1+w))))
 let b:=if z<t-1 then N else j;let L:=if 0<b then max L (t*(b+t-1-z)/(2*b))else L;let g:=q+F*S;let y:=e*t;let Y:=E*H
 if q+f*s<=Y then
  let v:=min T (S+H-L);let upper:=if 0<t then min E (g/t)else E
  if 2<E*v-(2-E)*max q (y-F*S)\/2*C<(E+upper)*(q+v)then return none
 if g<y then return some .large
 if S<=1 then return some .small
 if 249/250<=min f e then return some .corner
 let pass:=λ(loss cap:ℚ)=>let B:=min (cap*(g-y)) (min (quadraticQ g S cap) (quadraticQ (g+Y) (2*s) cap));let B:=if 0<s/\g<=2*y+Y then min B ((g-y)*(y+Y)/(2*s))else B;decide (F*g+E*(q+S)+(1-F)*min g Y-e*loss<=C\/B+E*(q+min T (S+H-loss))<=C)
 if pass L F then return some .direct
 if 1<=2*e/\1<s/\0<h then
  let μ:=(s-1)/h;let aligned:=max L (rate*(2*f*μ+s-2-H)/2);let oppositeCap:=min F (Z/(s*μ))
  if pass aligned F&&pass L oppositeCap then return some .signed
 return none
def highNode(c:QBox 4):Decision (QBox 4):=if(highLeaf c).isSome then .close else qSplit ![6,7,3,2] c
inductive LowClose|corner|domain|sum|slope|kink|slab|crossing|correction deriving DecidableEq
def lowParams(ext:Bool):ℚ×ℚ×ℚ:=if ext then(4/3,3/4,16/25)else(617/500,81/100,17/25)
def lowRoot(ext:Bool):QBox 5:=let (D,_,a):=lowParams ext;let P₀:=1+2*D*(1+D);let scale:QI:=⟨0,D*P₀⟩;let full:QI:=⟨0,P₀⟩;![scale,scale,full,full,⟨a,1⟩]
def twoEnds(x y l g v budget:ℚ):=let value:=λz=>z*x+y/max 1 (z+v);min budget (max (value (max l (min g (1-v)))) (value g))
def lowLeaf(ext:Bool)(c:QBox 5):Option LowClose:=Id.run do
 let (D,q,_):=lowParams ext;let T:=2+2*D;let C:=2+2*q;let P₀:=1+D*T;let R:=D*P₀;let ⟨m,M⟩:=c 0;let ⟨n,N⟩:=c 1;let ⟨s,S⟩:=c 2;let ⟨t,H⟩:=c 3;let ⟨a,A⟩:=c 4
 if ext=false/\6/5<=min m n/\max M N<=5/4/\49/50<=a/\33/10<=t then
  return some .corner
 let u:=min q (max 0 (m-D)/D^2);let v:=min q (max 0 (n-D)/D^2);let L:=twoEnds M N a 1 u (P₀-1);let ξ:=max 0 (m+n-2*D-(1-a)*(R-m)/a);let G:=if 0<ξ then(R-n)/(R-n+ξ)else 1;let J:=twoEnds N M 0 G v (P₀-1);let I:=1+L-2*a*m;let S:=min S I;let H:=min H (1+J);let goal:=C/A-q
 if S<s\/H<t\/S+H<=goal then return some .domain
 let s:=max s (goal-H);let t:=max t (goal-S);let k:=min (min H (T-a*s)) (min (H/(a+u)) (H/(a+min q (max 0 (s-1)/D))));let k:=if 0<n then min k (min (H*(1+M)/n) (H*(1+L-s)/(2*n)))else k
 if k+S<=goal then return some .sum
 let r:=if 0<t then min (2*A) ((q+T)/t)else 2*A;let r:=if 0<t/\0<m/\0<n then min r (q/t+(1+J-t)*(1/n+S/(t*m))/2)else r;let c₀:=2*a-1-r;let val:=k-min (c₀*s) (c₀*S)
 if val<=goal then return some .slope
 if k+(1-2*a)*s+r*k/a<=goal then return some .kink
 if n<=0 then return none
 let offset:=H*I/(2*n);let slope:=r+H/(2*n);let extra:=max 0 (r/a-1)*max 0 (k-a*s);let slab:=slope*S+offset+extra
 if slab<=goal then return some .slab
 let val:=min val slab;let val:=if 0<c₀ then min val ((slope*k+c₀*offset)/(slope+c₀))else val
 if val<=goal then return some .crossing
 if ext=false\/goal+1/5<val then return none
 if min m s<=0\/7/5<S\/t<3\/4<H\/m*t<S*N\/(8/25)*min m n<1+J-t\/a<r\/goal<slab-(2*a-1)*s then return none
 let bound:=1/5+(1+L-s)*H/(2*n)
 if 2233/500<bound then return none
 if 7/2<quadraticQ (203/250+bound+53/100*S) (m*t/N) 1 then return none
 return some .correction
def lowNode(ext:Bool)(c:QBox 5):Decision (QBox 5):=if(lowLeaf ext c).isSome then .close else qSplit ![4,4,3,4,25] c
structure Tape where
 D:RR
 A:Pl 2
 w:No 2
 x:NN->Pt
 F:NN->Rs 2
def Tape.radAt(r:Tape)(j:NN):=widths r.D (r.F j)
def Tape.invariant(r:Tape)(j:NN):=∀i,r.radAt j i i*|r.x j i|+r.radAt j i (other i)*|r.x j (other i)|<=2+2*r.D
def Tape.trace(r:Tape)(t:NN):=0<r.D/\r.D<=4/3/\legal r.w/\r.x 0=0/\r.F 0=prior 2 r.D/\(∀k≤t+1,good r.D (r.F k)/\fits (r.F k) r.A)/\∀k≤t,r.x (k+1)=r.A*ᵥ r.x k+coefficients (r.F k) (r.x k)+r.w k/\(∀i j,evals (r.F (k+1) i) (axis j)⊆evals (r.F k i) (axis j))/\∀j∈Set.Icc (k-1) k,∀i,∀f∈r.F (k+1) i,|dot f (r.x j)-(r.x (j+1)-coefficients (r.F j) (r.x j)) i|<=1
structure Trial extends Tape where
 t:NN
 i:F2
scoped notation "Tr"=>Trial
namespace Trial
variable (p:Tr)
def ready:=p.trace p.t/\∀j≤p.t,p.invariant j
def j:=other p.i
def pre:=p.x (p.t-1)
def z:=p.x p.t
def after:=p.x (p.t+1)
def m:=|p.D*p.pre p.i|
def nMag:=|p.D*p.pre p.j|
def s:=|p.z p.i|
def v:=|p.z p.j|
def f:=p.radAt p.t p.i p.i
def e:=p.radAt p.t p.i p.j
def G:=p.radAt p.t p.j p.j
def H:=p.radAt p.t p.j p.i
def a:=p.radAt (p.t+1) p.i p.i
def b:=p.radAt (p.t+1) p.i p.j
def U:=|p.after p.i|/p.D
def V:=|p.after p.j|/p.D
def r:=let S:=p.F p.t p.j;sSup ((λf=>|dot (f-center S) p.z|/p.D) '' S)
def high:=2*p.a*p.v<=1/p.D+p.r
def excess:=p.a*p.U+p.b*p.V-(2+2/p.D)
def test:=trigger p.D p.pre p.z (p.radAt (p.t-1)) (p.radAt p.t) p.i
def remedy:=threshold<p.D/\p.test/\p.excess<=p.a/5
end Trial
def phi(x:RR):=1+x+(max 0 (x-1))^2/4
def Trial.L(p:Tr):=let r:=p.radAt (p.t-1) p.i;r p.i*p.m+r p.j*p.nMag
def Trial.R(p:Tr)(q:RR):=(q+p.r)/p.v
def Trial.W(p:Tr)(q:RR):=p.U-1/p.D+p.b*p.v*p.R q/p.a
def Trial.htest(p:Tr):=p.a*(3/4+p.f*p.s+p.e*p.v-2*max (p.a*p.s) (p.e*p.v))+p.e*(3/4+p.r)<=7/2
def highPoint(p:Tr):Vec 4:=![p.f,p.e,p.s,p.v]
def lowPoint(p:Tr):Vec 5:=![p.m,p.nMag,p.s,p.v,p.a]
def lowCase(ext:Bool)(p:Tr):=p.ready/\¬p.high/\(ext=true↔threshold<p.D)
def plainStep(m:Memory)(v:Pt):Memory:=let f:=beforeSmall m v;⟨f,v,onRows (readRows f) coefficients v,0,.waiting⟩
def makeTape(A:Pl 2)(w:No 2)(bounded change:Bool):Tape:=let step:=if change then smallStep D else plainStep;let K:=if bounded then online D step else if change then corrected D else coefficient 2 D;let F:=λj=>let h:=path K A w 0 j;if bounded then readRows (memory D step h).files else rowsAt (prior 2 D) K h;⟨D,A,w,state K A w 0,F⟩
def Tape.event(r:Tape)(t:NN)(i:F2):=threshold<r.D/\trigger r.D (r.x (t-1)) (r.x t) (r.radAt (t-1)) (r.radAt t) i
def Tape.first(r:Tape)(t:NN)(i:F2):=r.event t i/\∀j<t,∀k,¬r.event j k
def Tape.later(r:Tape)(t:NN)(i:F2):=‖r.x t‖<=P r.D/\|r.x t (other i)|<=13/4/\r.radAt t i i*|r.x t i|+r.radAt t i (other i)*|r.x t (other i)|<=2+2*r.D
abbrev HVec(n:NN):=Fin n->ZZ
abbrev Simplex(n:NN):=Fin n->HVec n
def atom(i:Fin n):HVec n:=λj=>if i=j then 1 else 0
def hdProd(x y:HVec n):=((List.finRange n).map λi=>x i*y i).sum
def hscale(c:ZZ)(x:HVec n):HVec n:=λj=>c*x j
scoped notation "scl"=>hscale
def sameH(x y:HVec n):=List.ofFn x==List.ofFn y
def tabulateH(xs:List (HVec n)):List (HVec n):=let data:=xs.map Array.ofFn;data.map λa i=>a[i.val]?.getD 0
def primH(x:HVec n):HVec n:=let g:=(List.ofFn x).foldl (λd v=>Nat.gcd d v.natAbs) 0;if g<=1 then x else λi=>x i/(g:ZZ)
def uniqueBy{α:Type}(eq:α->α->Bool)(l:List α):List α:=l.foldl (λr x=>if r.any (eq x)then r else r++[x]) []
def rankH(xs:List (HVec n)):NN:=let step:=λ(s:NN×List (HVec n)) (i:Fin n)=>match s.2.find? (λv=>v i !=0)with
 |none=>s
 |some u=>let reduce:=λv:HVec n=>if v i=0 then v else primH (scl (u i) v-scl (v i) u);(s.1+1,tabulateH (s.2.map reduce));((List.finRange n).foldl step (0,xs)).1
structure DomainCell(n:NN) where
 planes:List (HVec n)
 verts:List (HVec n)
def startCube(n:NN):DomainCell (n+1):=let axes:=(List.finRange n).map λi=>atom i.castSucc;let vs:=(List.range (2^n)).map λk=>λi:Fin (n+1)=>if i.val=n\/k.testBit (n-1-i.val)then(1:ZZ)else 0;⟨axes++axes.map (λf=>atom (Fin.last n)-f),vs⟩
def crossing(P:List (HVec n))(x y:HVec n):=let shared:=P.filter λf=>hdProd x f==0&&hdProd y f==0;decide (n-2<=shared.length)&&rankH shared==n-2
def clipCell(s:DomainCell n)(f:HVec n):Option (DomainCell n):=let v:=λx=>hdProd f x;if s.verts.all (λx=>decide (0<=v x))then some s else if s.verts.all (λx=>decide (v x<=0))then none else let pos:=s.verts.filter λx=>decide (0<v x);let neg:=s.verts.filter λy=>decide (v y<0);let added:=pos.flatMap λx=>(neg.filter (crossing s.planes x)).map λy=>primH (scl (v x) y-scl (v y) x);let both:=(s.verts.filter λx=>decide (0<=v x))++tabulateH added;let cmp:=λx y=>!(List.ofFn y).lex (List.ofFn x);some ⟨s.planes++[f],(uniqueBy sameH both).mergeSort cmp⟩
def clipAll(s:DomainCell n)(xs:List (HVec n)):=xs.foldlM clipCell s
def pyramid(planes:List (HVec n)):NN->List (HVec n)->List (List (HVec n))|0,vs=>if vs.length=1/\rankH vs=1 then[vs]else[]|d+1,vs=>if rankH vs≠d+2 then[]else if vs.length=d+2 then[vs]else let x:=vs.headD 0;let fs:=(planes.filter λf=>hdProd f x !=0).map λf=>vs.filter (λv=>hdProd f v==0);let ok:=fs.filter (λa=>decide (d+1<=a.length)&&rankH a==d+1);let faces:=uniqueBy (λa b=>a.map List.ofFn==b.map List.ofFn) ok;faces.flatMap λface=>(pyramid planes d face).map (x::·)
def cones(s:DomainCell (n+1)):List (Simplex (n+1)):=(pyramid s.planes n s.verts).map λa=>λi=>a[i.val]?.getD 0
def edgeLen(x y:HVec (n+1)):ℚ:=let a:=x (Fin.last n);let b:=y (Fin.last n);let z:=scl b x-scl a y;(hdProd z z:ℚ)/((a*b:ZZ):ℚ)^2
def longest(s:Simplex (n+1)):Fin (n+1)×Fin (n+1):=let pairs:=(List.finRange (n+1)).flatMap λi=>((List.finRange (n+1)).filter (λj=>decide (i<j))).map λj=>(i,j);let dist:=λij:Fin (n+1)×Fin (n+1)=>edgeLen (s ij.1) (s ij.2);pairs.foldl (λi j=>if dist i<dist j then j else i) (pairs.headD (0,0))
def splitEdge(s:Simplex (n+1))(i j:Fin (n+1)):=let m:=primH (scl (s j (Fin.last n)) (s i)+scl (s i (Fin.last n)) (s j));(Function.update s i m,Function.update s j m)
def represents(s:Simplex n)(x:Vec n):=∃w:Vec n,(∀j,0<=w j)/\∀i,x i=∑j,w j*(s j i:RR)
def positiveLast(s:Simplex (n+1)):=∀i,0<s i (Fin.last n)
def onForm(f:HVec n)(x:Vec n):=∑i,(f i:RR)*x i
abbrev Expn(n:NN):=Fin n->NN
abbrev TermZ(n:NN):=Expn n×ZZ
structure SP(n:NN) where
 terms:List (TermZ n)
def samePower(a b:Expn n):=List.ofFn a==List.ofFn b
def gather(done:List (List NN×ZZ))(a:List NN×ZZ):=match done with
|[]=>[a]
|b::bs=>if a.1==b.1 then(a.1,a.2+b.2)::bs else a::done
def collectTerms(l:List (TermZ n)):SP n:=let terms:=(l.filter λa=>a.2 !=0).map λa=>(List.ofFn a.1,a.2);let sorted:=terms.mergeSort (λa b=>!b.1.lex a.1);let done:=(sorted.foldl gather []).filter λa=>a.2 !=0;⟨done.map λa=>((λi=>a.1[i.val]?.getD 0),a.2)⟩
def SP.const(k:ZZ):SP n:=⟨[(0,k)]⟩
def SP.coord(i:Fin n):SP n:=⟨[(λj=>if i=j then 1 else 0,1)]⟩
def SP.byInt(k:ZZ)(p:SP n):SP n:=⟨p.terms.map λa=>(a.1,k*a.2)⟩
instance (n m:NN):OfNat (SP n) m:=⟨SP.const m⟩
instance (n:NN):Add (SP n):=⟨λp q=>collectTerms (p.terms++q.terms)⟩
instance (n:NN):Neg (SP n):=⟨SP.byInt (-1)⟩
instance (n:NN):Sub (SP n):=⟨λp q=>p+-q⟩
instance (n:NN):Mul (SP n):=⟨λp q=>collectTerms<| p.terms.flatMap λa=>q.terms.map λb=>(a.1+b.1,a.2*b.2)⟩
def SP.coeff(p:SP n)(e:Expn n):=(p.terms.map λa=>if samePower a.1 e then a.2 else 0).sum
def SP.nonneg(p:SP n):=p.terms.all λa=>decide (0<=a.2)
def SP.fourth(p:SP n):=p.terms.all λa=>(List.ofFn a.1).sum==4
def SP.value(p:SP n)(x:Vec n):=(p.terms.map λa=>(a.2:RR)*∏ i,x i^(a.1 i)).sum
def linearSP(s:Simplex n)(f:HVec n):SP n:=collectTerms ((List.finRange n).map λj=>((λi=>if i=j then 1 else 0),hdProd f (s j)))
def inputs(s:Simplex n)(i:Fin n):=linearSP s (atom i)
def SP.bernsteinStep(p:SP n)(j:Fin n):SP n:=let d:=p.terms.foldl (λk a=>max k (a.1 j)) 0;collectTerms (p.terms.flatMap λa=>(List.range (d-a.1 j+1)).map λi=>(Function.update a.1 j (a.1 j+i),a.2*(Nat.choose (d-a.1 j) i:ZZ)))
def SP.cubeCheck(p:SP n):=((List.finRange n).foldl SP.bernsteinStep p).nonneg
inductive PivotCase|onePlusL|oneMinusL|twoPlusS|twoPlusL|twoMinusL|twoMinusS deriving DecidableEq
def PivotCase.first:PivotCase->Bool|.onePlusL|.oneMinusL=>true|_=>false
def PivotCase.plus:PivotCase->Bool|.onePlusL|.twoPlusS|.twoPlusL=>true|_=>false
def PivotCase.small:PivotCase->Bool|.twoPlusS|.twoMinusS=>true|_=>false
inductive Boundary|zero|one|right|left|center deriving DecidableEq
structure EndCase where
 sig:ZZ
 kind:Boundary
 side:ZZ deriving DecidableEq
def endpoints(c:PivotCase):List EndCase:=([-1,1]:List ZZ).flatMap λs=>let one:=if c=.twoMinusS then[EndCase.mk s .one 1,⟨s,.one,-1⟩]else[⟨s,.one,0⟩];[⟨s,.zero,-1⟩]++one++[⟨s,.right,1⟩,⟨s,.left,-1⟩]++if c=.twoMinusS then[⟨s,.center,-1⟩,⟨s,.center,1⟩]else[]
def cornerBit(j k:NN):ZZ:=if j.testBit k then 1 else-1
def pivotHalfspaces(c:PivotCase)(e:EndCase):List (HVec 4):=let a:HVec 4:=atom 0;let b:HVec 4:=atom 1;let u:HVec 4:=atom 2;let r:=scl e.sig u;let slab:=λf=>[u-scl e.sig f,scl e.sig f];(if c.small then b-a else a-b)::match e.kind with
 |.zero=>[b-a]
 |.one=>[a+b-r,b+r-a]++if e.side=0 then[]else[scl e.side (r-a)]
 |.right=>slab (a+b)
 |.left=>slab (a-b)
 |.center=>slab a
def pivotRoots(c:PivotCase)(e:EndCase):List (Simplex 4):=((clipAll (startCube 3) (pivotHalfspaces c e)).map cones).getD []
def pivotForm(c:PivotCase)(ep:EndCase)(z:Fin 4->SP 4)(j:Fin 64):SP 4:=let a:=z 0;let b:=z 1;let u:=z 2;let t:=z 3;let r:=SP.byInt ep.sig u;let (den,p,k):=match ep.kind with
 |.zero=>(b,0,-a)
 |.one=>(b,b,r-a)
 |.right=>(u,SP.byInt ep.sig (a+b),u)
 |.left=>(u,SP.byInt ep.sig (a-b),-u)
 |.center=>(u,SP.byInt ep.sig a,0);let sg:=λk=>cornerBit j.val k;let atEnd:=λk=>SP.byInt (sg k);let h:=if c=.twoMinusS then(if sg 5<0 then b-a else t)else atEnd 5 (if c.first then t-a else t);let m:=if c=.twoMinusS/\0<sg 4*ep.side then 0 else atEnd 4 (if c.first then t-b else t);let w:=if c=.twoMinusS then(if 0<sg 1 then 0 else-t)else atEnd 1 (if c.first then t-u else t);let e:=atEnd 3 (if c.first then t else t-a);let f:=atEnd 2 (if c.first then t else t-b);let y:=atEnd 0 (if c.first then t else t-u);let cost₀:=2*t-(if c.first then b else a);let L:=(h*f-m*e)*r+(a*f-b*e)*w+(b*h-a*m)*y;let θ:=h*den+m*k+w*p;let slope:=(f-cost₀)*den-m*k-w*p;let ps:=a*θ+b*(e*den+f*k+y*p);let margin:=2*t*t*t+(if c.plus then L else-L);let gap:=4*margin*den-2*slope*t*t;match c with
|.onePlusL=>gap-t*ps
|.oneMinusL=>gap
|.twoPlusS|.twoPlusL=>gap-2*t*ps
|.twoMinusL=>gap-b*(t-u)*(t*den+θ)
|.twoMinusS=>if 0<ep.side then gap+2*(t-b)*ps else gap
def pivotNode(c:PivotCase)(ep:EndCase)(j:Fin 64)(s:Simplex 4):Decision (Simplex 4):=let p:=pivotForm c ep (inputs s) j;if !p.fourth then .fail else if p.nonneg then .close else let (i,k):=longest s;let (l,r):=splitEdge s i k;if i=k then .fail else .branch l r
structure PlusKey where
 short:Bool
 branch:Bool
 ePos:Bool
 mPos:Bool
 test:Fin 4 deriving DecidableEq
def PlusKey.used(k:PlusKey):=k.short||!k.branch||k.test==3
def positiveForm(k:PlusKey):SP 4:=let x:SP 4:=SP.coord 0;let b:SP 4:=SP.coord 1;let H:SP 4:=SP.coord 2;let R:SP 4:=SP.coord 3;let (A,den):=if k.short then((if k.branch then 1+x else x),2)else if k.test=3 then((if k.branch then 1+b*x else x),1+b)else(x,1);let a:=b*A;let F:=H*R;let h:=(1-b)*den+(b*den-a)*H;let f:=den-(b*den-a)*F;let m:=if k.mPos then 1-b else b-1;let e:=if k.ePos then(1:SP 4)else-1;let P₀:=e*den*den-A*((2-b)*den-h);let Q₀:=(2-b)*den-f-A*m;let B:=b*(P₀+A*Q₀);let r₀:=if k.short then 2*a-b*den else A*(1+b)-den;let r:=![-den,0,a,r₀] k.test;let u:=if k.test=0\/(k.test=3/\k.branch=false)then-r else r;let cap:=if k.short then(if k.test=2\/(k.test=1/\k.branch=false)then b*den-r else 2*(b*den-a))else(if k.test=0 then 0 else b*den-r);2*den*den*den-(H-F)*cap*B-b*Q₀*den*den-(P₀*m-Q₀*f)*r-b*e*P₀*(den-u)
structure Probe where
 i:F2
 H:Pl 2
 d:Pt
 z:Pt
 w:Pt
namespace Probe
variable (b:Probe)
def x:=b.H*ᵥ b.z+b.w
def s:=dot b.d b.x
def g:=dot b.d (b.H*ᵥ b.x)
def data:=(∀j,0<=b.d j/\|b.H b.i j|+b.d j<=1/\|b.H (other b.i) j|<=1)/\‖b.w‖<=1/\|b.w b.i|+|dot b.d b.z|<=1
def aim(l:RR):=|b.g-l*b.s|<=2+(2-b.d (other b.i))*|b.s|
def exitData(D:RR):=b.data/\2<=D/\‖b.z‖<=D/\1<‖b.x‖/\¬nowTest D b.z b.x/\|b.s|<=1/D
def second(D l:RR)(w':Pt):=D•(b.H*ᵥ b.x-l•b.x)+w'
def survives(D:RR)(w':Pt):=‖w'‖<=1/\|w' b.i|+D*|b.s|<=1
end Probe
def pivotDomain(c:PivotCase)(ep:EndCase)(x:Vec 4):=ep∈endpoints c/\x 3=1/\x 0≠x 1/\(∀i:Fin 3,0<x i.castSucc/\x i.castSucc<1)/\∀f∈pivotHalfspaces c ep,0<=onForm f x
inductive ZoneFamily|capped|large|full|wide deriving DecidableEq
inductive Orientation|pp|mp|mm deriving DecidableEq
structure SecKey where
 family:ZoneFamily
 orientation:Orientation
 zone:Fin 3
 row:F2 deriving DecidableEq
scoped notation "SK"=>SecKey
variable (z:SK)
namespace SecKey
variable (k:SK)
def σ:ZZ:=if k.orientation=.pp then 1 else-1
def e:ZZ:=if k.orientation=.mm then-1 else 1
def ε:ZZ:=if k.zone=2 then-1 else 1
def τ:ZZ:=if k.zone=0 then-1 else 1
def ν:ZZ:=if k.family=.wide then 2 else 1
def special:=k.orientation==.pp&&k.zone==0
def allowAlt:=k.zone==2&&decide (k.σ<0)
def projections:List ZZ:=if k.zone=0/\k.σ<0 then[0,-1]else if k.zone=1/\0<k.σ then[0,1]else if k.e≠k.ε then[0,k.e]else[0,1,-1]
end SecKey
abbrev LF:=HVec 5
def lp:LF:=atom 0
def lk:LF:=atom 1
def lu:LF:=atom 2
def lv:LF:=atom 3
def lc:LF:=atom 4
def lSum:=lc+lk+lp
structure RowRange where
 floor:LF
 cap:LF
 limit:LF
structure SecBase where
 cuts:List LF
 ranges:F2->RowRange
 lower:ZZ×ZZ
def sectionBases:List SecBase:=let a:=scl z.e (lu+scl z.σ lv);let (h,limit):=match z.orientation with
 |.pp=>(a,(0:LF))
 |.mp=>(lu,lv)
 |.mm=>(lv,lu);let limits:=λj=>if z.zone≠0/\j=z.row then limit else 0;let cap:=λj=>if j=z.row then lSum-scl 2 h else lSum;let init:=[lk-lu,lp-lv,a,lc-a];let common:=init++[lc-scl 2 lp];let make:=λ(rules:List LF) (q:ZZ×ZZ)=>SecBase.mk (common++rules) (λj=>⟨0,cap j,limits j⟩) q;let w:=lk-lp;match z.family with
|.large=>let ranges:=λj=>RowRange.mk (scl 2 (lp+lc)-cap (1-j)) (cap j) (limits j);[⟨init++[lk-h,lc+lk-h-scl 2 lp],ranges,(1,2)⟩]
|.capped=>[true,false].map λ(high:Bool)=>let top:=λj=>if high/\j=z.row then cap j else lSum-scl 2 lp;⟨common++[lk+lp-lc,if high then h-lp else lp-h],λj=>⟨0,top j,limits j⟩,(0,1)⟩
|.full=>[make [] (1,1)]
|.wide=>if z.special then[make [scl 4 w-scl 3 lc,lc-scl 4 lp] (1,1),make [scl 3 lc-scl 4 w,scl 2 w-lc,scl 2 lc-scl 5 lp] (8,7),make [lc-scl 2 w,scl 4 w-lc,scl 3 lc-scl 8 lp] (4,3),make [lc-scl 4 w,scl 5 lc-scl 16 lp] (8,5)]else[make [] (1,1)]
structure Response where
 v:LF
 noise:LF
 mu:LF
 loss:LF
structure SectionRoot where
 vertices:Simplex 5
 xx:F2->Response
 yy:F2->Response
 lower:ZZ×ZZ
def breakpoints(zone:Fin 3)(r:RowRange):List LF:=let h:=lSum-scl 2 lk;let p:=lSum-scl 2 lp;let zeroes:=[lc-lk-lp,lSum-scl 2 lc];let cuts:=if zone=0 then[h,p]else(if zone=1 then p else h)::zeroes;let b:=scl 2 lc-lSum;uniqueBy sameH ([r.floor,r.cap]++cuts++if sameH r.limit 0 then[]else[b,b+scl 2 r.limit])
def descriptors(part:DomainCell 5)(zone:Fin 3)(lo hi limit:LF):F2->Response:=let z:=part.verts.foldl (·+·) 0;let middle:=lo+hi;let c:=scl 2 lSum-middle;let le:=λf g:LF=>hdProd (g-f) z>=0;let less:=λ(a b f g:LF)=>if le f g then a else b;let values:=λx:LF=>let t:=lSum-x;let h:=less (scl 2 lc) (scl 2 (lp+lk)) lc (lp+lk);let h:=less h t (scl 2 h) c;let n₀:=less (scl 2 lp) t (scl 4 lp) c;let m₀:=less (scl 2 lk) t (scl 4 lk) c;let n₁:=if zone=2 then h-m₀ else n₀;let m₁:=if zone=1 then h-n₀ else m₀;let d:=scl 2 (lk+lp-lc)+middle;let loss:=if le d 0 then 0 else less (scl 2 limit) (lk+lp-lc+x) (scl 4 limit) d;Response.mk x n₁ m₁ loss;![values lo,values hi]
def outsidePair(lo hi:LF):List LF->DomainCell 5->List (DomainCell 5)|[],c=>[c]|f::fs,c=>((clipCell c (lo-f)).toList++(clipCell c (f-hi)).toList).flatMap (outsidePair lo hi fs)
def sectionPieces(s:DomainCell 5)(zone:Fin 3)(r:RowRange):List (DomainCell 5×(F2->Response)):=let tests:=breakpoints zone r;(tests.filter λlo=>!sameH lo r.cap).flatMap λlo=>((clipCell s (lo-r.floor)).toList).flatMap λt=>(tests.filter λhi=>!sameH hi r.floor&&!sameH hi lo).flatMap λhi=>((clipAll t [r.cap-hi,hi-lo]).toList).flatMap λu=>let rest:=tests.filter λf=>!sameH f lo&&!sameH f hi;(outsidePair lo hi rest u).map λv=>(v,descriptors v zone lo hi r.limit)
def sectionRoots:List SectionRoot:=(sectionBases z).flatMap λb=>((clipAll (startCube 4) b.cuts).toList).flatMap λc=>let halves:=if z.zone=0 then[(0:LF)]else[lk+lp-lc,lc-lk-lp];halves.flatMap λf=>(clipCell c f).toList.flatMap λd=>(sectionPieces d z.zone (b.ranges 0)).flatMap λ(p,x)=>(sectionPieces p z.zone (b.ranges 1)).flatMap λ(u,y)=>(cones u).map λv=>⟨v,x,y,b.lower⟩
abbrev Poly5:=SP 5
structure LinearQ where
 base:Poly5
 dq:Poly5
 ds:Poly5
structure Polarized where
 aim:LinearQ
 dr:Poly5
 transfer:Poly5
 step:Poly5
 extra:List LinearQ
def LinearQ.plus(u v:LinearQ):LinearQ:=⟨u.base+v.base,u.dq+v.dq,u.ds+v.ds⟩
def Polarized.plus(u v:Polarized):Polarized:=⟨u.aim.plus v.aim,u.dr+v.dr,u.transfer+v.transfer,u.step+v.step,List.zipWith LinearQ.plus u.extra v.extra⟩
structure EndpointPoly where
 x:Poly5
 noise:Poly5
 mu:Poly5
 loss:Poly5
def atVertexForms(s:Simplex 5)(a:Response):EndpointPoly:=⟨linearSP s a.v,linearSP s a.noise,linearSP s a.mu,linearSP s a.loss⟩
def polarize(alt:Bool)(s:Simplex 5)(first Y:EndpointPoly)(x:Poly5):Polarized:=let a₀:=inputs s;let p:=a₀ 0;let k:=a₀ 1;let u:=a₀ 2;let v:=a₀ 3;let t:=a₀ 4;let y:=Y.x;let a:=SP.byInt z.e (u+SP.byInt z.σ v);let ka:=if z.row=0 then k*a else u*t;let r:=if z.row=0 then first.loss else Y.loss;let (dx,dy):=if alt then(r,(0:Poly5))else(0,r);let A₀:=SP.byInt (-z.e*z.τ*z.σ*z.ε) (v*y*t);let A₁:=SP.byInt (z.e*z.τ) (k*p);let B₀:=SP.byInt (-z.τ*z.σ) (v*x*t);let B₁:=SP.byInt z.τ (p*t);let (h₀,h₁):=if z.row=0 then(A₀,A₁)else(B₀,B₁);let r₀:=(k*a*first.noise+u*t*Y.noise)*x+first.mu*A₀+Y.mu*B₀;let r₁:=first.mu*A₁+Y.mu*B₁;let d₀:=2*ka*(v-dx)*x+2*(u-dy)*h₀;let d₁:=2*(u-dy)*h₁;let c₀:=4*k*p*t*t;let c₁:=2*p*(2*k*t-k*a-u*t);let m:=SP.byInt z.ν;let transfer:=2*p*(SP.byInt z.e (k*a*x)-SP.byInt z.ε (u*y*t));let extra:List LinearQ:=if z.family=.large then let gap:=2*(t+p)-x-y;let head₀:=2*p*t;let head₁:=2*p-x-y;[⟨gap*t*t*t,0,0⟩,⟨head₀*t*t,head₁*t*t,0⟩,⟨head₀*k*p,head₁*k*p,0⟩]else if z.family=.wide/\z.special=false then let W:=if z.row=0 then first else Y;let low:=4*p*u*t-(u*W.noise-SP.byInt (z.τ*z.σ) (v*W.mu))*x;let slope:=SP.byInt z.τ (p*W.mu);[⟨p*low+8*p*u*t*t,-4*u*t*t,-p*slope⟩,⟨low*t+8*p*u*t*t,0,-t*slope⟩]else[];⟨⟨m (c₀-r₀)+d₀,m c₁,d₁-m r₁⟩,SP.byInt (2*(2*z.ν-1)) (ka*p),transfer,-2*k*p*p,extra⟩
def sectionForms(root:SectionRoot)(alt:Bool)(s:Simplex 5):List (List Poly5):=let X:=λi=>atVertexForms s (root.xx i);let headers:=[(SP.byInt root.lower.1 (inputs s 0),root.lower.2),(inputs s 4,(2:ZZ))];(List.finRange 2).flatMap λj=>let y:=atVertexForms s (root.yy j);let f:=λa b=>polarize z alt s (X a) y (X b).x;[f 0 0,f 1 1,(f 0 1).plus (f 1 0)].flatMap λp=>z.projections.flatMap λss=>headers.map λ(q,d)=>let sub:=λa:LinearQ=>SP.byInt d a.base+q*(a.dq+SP.byInt ss a.ds);(sub p.aim+q*SP.byInt |ss| p.dr)::(SP.byInt d p.transfer+SP.byInt ss (q*p.step))::p.extra.map sub
structure Multiplier where
 alternate:Bool
 column:NN
 dNum:ZZ
 dDen:ZZ
 zNum:ZZ
 zDen:ZZ deriving DecidableEq
def positiveCombination(m:Multiplier)(row:List Poly5):Bool:=match row with
|f::g::hs=>let h:=if m.column=0 then some (0:Poly5)else hs[m.column-2]?;match h with
 |none=>false
 |some v=>let p:=SP.byInt (m.dDen*m.zDen) f+SP.byInt (m.dNum*m.zDen) g+SP.byInt (m.zNum*m.dDen) v;row.all SP.fourth&&p.nonneg
|_=>false
def sectionLeaf(root:SectionRoot)(s:Simplex 5)(m:Multiplier):=let data:=sectionForms z root m.alternate s;(!m.alternate||z.allowAlt)&&decide (0<m.dDen/\0<m.zDen/\0<=m.zNum/\m.column≠1/\(m.column=0->m.zNum=0))&&!data.isEmpty&&data.all (positiveCombination m)
structure ConflictRow where
 power:Expn 5
 f:ZZ
 g:ZZ
def conflictRows(r:List Poly5):List ConflictRow:=match r with
|f::g::_=>let rev:=λa:Expn 5=>(List.ofFn a).reverse;let exps:=uniqueBy samePower ((f.terms++g.terms).map Prod.fst);(exps.mergeSort (λa b=>!(rev b).lex (rev a))).map λe=>⟨e,f.coeff e,g.coeff e⟩
|_=>[]
def firstConflict(rows:List ConflictRow):List (Expn 5):=Id.run do
 let mut lower:Option (ℚ×Expn 5):=none;let mut upper:Option (ℚ×Expn 5):=none
 for v in rows do
  if v.g=0 then
   if v.f<0 then return[v.power]
  else
   let d:=-(v.f:ℚ)/(v.g:ℚ)
   if 0<v.g then
    if lower.all (λl=>decide (l.1<d))then lower:=some (d,v.power)
   else if upper.all (λu=>decide (d<u.1))then upper:=some (d,v.power)
   if let some (l,x):=lower then
    if let some (u,y):=upper then
     if u<l then return[x,y]
 return[]
def conflictEdge(s:Simplex 5)(keys:List (Expn 5)):Fin 5×Fin 5:=let idx:=List.finRange 5;let fallback:=λx:Expn 5=>match idx.filter (λi=>x i !=0)with
 |i::j::_=>(i,j)
 |_=>longest s;match keys with
|[x,y]=>if samePower x y then fallback x else let d:=λi=>(x i:ZZ)-y i;(idx.foldl (λi j=>if d i<d j then j else i) 0,idx.foldl (λi j=>if d j<d i then j else i) 0)
|[x]=>fallback x
|_=>longest s
def sectionEdge(root:SectionRoot)(s:Simplex 5):=if z.family=.capped then let rows:=(sectionForms z root z.allowAlt s).flatMap conflictRows;conflictEdge s (firstConflict rows)else longest s
inductive SectionWitness|leaf (values:Multiplier)|split (left right:SectionWitness)
def checkSection(z:SK)(root:SectionRoot):NN->Simplex 5->SectionWitness->Bool|_,s,.leaf m=>sectionLeaf z root s m|0,_,.split _ _=>false|depth+1,s,.split l r=>let (i,j):=sectionEdge z root s;let (a,b):=splitEdge s i j;i !=j&&checkSection z root depth a l&&checkSection z root depth b r
structure SectionData where
 p:RR
 k:RR
 u:RR
 v:RR
 x:RR
 y:RR
 q:RR
 s:RR
scoped notation "SD"=>SectionData
namespace SectionData
variable (w:SD)
def base:Vec 5:=![w.p,w.k,w.u,w.v,1]
def a(z:SK):=(z.e:RR)*(w.u+z.σ*w.v)
def b:=w.u/w.k
def α(z:SK):=if z.row=0 then w.a z else w.b
def h(z:SK):=max (w.a z) (max w.u w.v)
def total:=1+w.k+w.p
def η(z:SK):=|w.k*w.x-z.ε*w.y|/w.p
def response(i:F2):=if i=0 then w.x else w.y
def top(z:SK)(i:F2):=if i=z.row then w.total-2*w.h z else w.total
end SectionData
def SecKey.atResponse(w:SD)(i:F2)(r:RR):Vec 3:=let c:=w.total-r;let high:=min (min 2 (2*(w.p+w.k))) c;let m:=min (2*w.k) c;let n₀:=min (2*w.p) c;let l:=if z.σ<0/\z.zone≠0/\i=z.row then min w.u w.v else 0;let loss:=max 0 (min (2*l) (w.k+w.p-1+r));![if z.zone=2 then high-m else n₀,if z.zone=1 then high-n₀ else m,loss]
def sectionRadius(w:SD)(i:F2):=let a:=z.atResponse w i (w.response i);a 0*w.x/(2*w.p)+a 1*w.η z/(2*w.k)
def sectionLoss(w:SD)(alt:Bool):=let r:=z.atResponse w z.row (w.response z.row) 2;if alt then(w.v-r)*w.x/w.p+w.b*w.η z else w.v*w.x/w.p+(w.b-r/w.k)*w.η z
def sectionGap(w:SD)(alt:Bool):=(z.ν:RR)*(2+(2-w.a z-w.b)*w.q-w.a z*sectionRadius z w 0-w.b*sectionRadius z w 1)+w.α z*(sectionLoss z w alt+(2*(z.ν:RR)-1)*|w.s|)
def sectionDomain(w:SD):=let p:=w.p;let k:=w.k;let q:=w.q;let T:=w.x+w.y;p∈Set.Ioc (0:RR) 1/\k∈Set.Ioc (0:RR) 1/\w.u∈Set.Icc 0 k/\w.v∈Set.Icc 0 p/\w.a z∈Set.Icc (0:RR) 1/\(∀i,w.response i∈Set.Icc 0 (w.top z i))/\(z.zone=0->k*w.x<=w.y)/\(z.zone=1->w.y<=k*w.x)/\p*w.s=(z.e:RR)*w.a z*w.x-z.ε*w.b*w.y/\|w.s|<=q/\q<=1/2/\match z.family with
|.capped=>p<=1/2/\1<=k+p/\max w.x w.y<=w.total-2*p
|.large=>p/2<=q/\q<=p/\w.h z<=k/\2*p<=1+k-w.h z/\2+2*p<=T/\2*p<=q*(T-2*p)
|.full=>p<=q
|.wide=>p<=q/\2+2/q<sectionRadius z w z.row
def sectionGoal(w:SD):=∃alt:Bool,(alt=true->z.allowAlt=true)/\0<=sectionGap z w alt
def interp(t x y:RR):=(1-t)*x+t*y
def responseOn(w:SD)(i:F2)(r:F2->Response):=let atBase:=λf=>onForm f w.base;let mix:=λ(t:RR) (f:Response->LF)=>interp t (atBase (f (r 0))) (atBase (f (r 1)));atBase (r 0).v<=w.response i/\w.response i<=atBase (r 1).v/\∀t∈Set.Icc (0:RR) 1,z.atResponse w i (mix t Response.v)=![mix t Response.noise,mix t Response.mu,mix t Response.loss]
def coveredSection(root:SectionRoot)(w:SD):=positiveLast root.vertices/\represents root.vertices w.base/\0<root.lower.2/\0<=root.lower.1/\(root.lower.1:RR)*w.p<=root.lower.2*w.q/\(0<w.s->(1:ZZ)∈z.projections)/\(w.s<0->(-1:ZZ)∈z.projections)/\responseOn z w 0 root.xx/\responseOn z w 1 root.yy
def picked(Z V:Pt)(E:Rs 2):=2<=D/\good 1 E/\((‖Z‖<=D/\nowTest D Z V/\E=single Z V)\/(D<=‖Z‖/\selected D Z V E))
def physical(c:F2->Pt)(E:Rs 2):Rs 2:=λi=>(λf=>D•(c i+f)) '' E i
structure SwitchPair where
 D:RR
 Z:Pt
 V:Pt
 E:Rs 2
 i:F2
 f:Pt
 d:Pt
scoped notation "Sw"=>SwitchPair
namespace SwitchPair
variable (b:Sw)
def valid:=picked b.D b.Z b.V b.E/\pairIn (b.E b.i) b.f b.d/\|dot b.d b.V|<=1/b.D
def R(j:F2):=rad (evals (single b.Z b.V j) b.V)
def F:=|dev b.E b.i b.f b.V|
def distance:=b.R b.i-|dev (single b.Z b.V) b.i b.f b.V|
def ν:RR:=if b.E b.i=single b.Z b.V b.i then 1 else 2
def margin:=2+(2-oneNorm b.d)/b.D-|b.d 0| *b.R 0-|b.d 1| *b.R 1
def gap(loss:RR):=b.ν*b.margin+|b.d b.i| *(loss+(2*b.ν-1)*|dot b.d b.V|)
def prediction:=0<=b.margin+|b.d b.i| *(b.R b.i-b.F+|dot b.d b.V|)
end SwitchPair
def zeroLoss(b:Sw):=let j:=dominant b.Z;|dot b.d b.Z| *|b.V j|/‖b.Z‖+|b.d (other j)| *|b.V (other j)|
def relaxedGap(w:SD):=(z.ν:RR)*(2+(2-w.a z-w.b)*w.q-w.a z*sectionRadius z w 0-w.b*sectionRadius z w 1)+w.α z*(w.v*w.x/w.p+w.b*w.η z+(2*(z.ν:RR)-1)*|w.s|)
abbrev Euclid(m:NN):=EuclideanSpace RR (Fin m)
def normalLaw(m:NN):=ProbabilityTheory.stdGaussian (Euclid m)
def sectionMass{X:Type} {k:NN}(F:Set (X×Euclid k))(x:X):=(normalLaw k).real {z|(x,z)∈F}
def groupMean(k:NN)(x:Vec n):Vec k:=λi=>let m:=n/k;(∑r:Fin n,if r.val/m=i.val then x r else 0)/(m:RR)
def replicateGroups{k:NN}(n:NN)(x:Vec k):Vec n:=λr=>if h:r.val/(n/k)<k then x ⟨_,h⟩else 0
def groupPlant{k:NN}(n:NN)(B:Pl k):Pl n:=Matrix.of λr s=>let m:=n/k;if h:r.val/m<k/\s.val/m<k then B ⟨_,h.1⟩ ⟨_,h.2⟩/(m:RR)else 0
abbrev Dated(n:NN):=(t:NN)->(Fin (t+1)->Vec n)->Vec n
def dated(K:Pol n):Dated n:=λ_ h=>K (List.ofFn h)
def undated(U:Dated n):Pol n|[]=>0|x::xs=>U xs.length (x::xs).get
def prefixScale(K:Pol n):=let ρ:=1+factor n/D;if 1<‖K [0]‖/\‖K [0]‖<ρ then ρ else 1
def scaled(K:Pol n):Pol n:=λh=>let r₀:=prefixScale D K;r₀•K (h.map λx=>r₀⁻¹•x)
def signed(σ x:Vec n):Vec n:=λi=>σ i*x i
def conjugate(σ:Vec n)(A:Pl n):Pl n:=Matrix.of λi j=>σ i*A i j*σ j
structure LocalPlay(n:NN) where
 signs:Vec n
 xs:List (Vec n)
 F:Rs n
 u:Vec n
 crossed:Bool
 switchTime:Option NN
def localStep(K:Pol n)(m:LocalPlay n)(v:Vec n):LocalPlay n:=let τ:=factor n/D;let u₀:=K [0];if m.crossed=false/\‖u₀‖<=1/\‖v‖<τ then let σ:=λi=>sign (u₀ i)*sign (v i);let z:=signed σ v;⟨σ,[0,z],update (prior n D) 0 (z-u₀),K [0,z],false,none⟩else let z:=signed m.signs v;let xs:=m.xs++[z];let F:=update m.F (lastState m.xs) (z-m.u);let stop:=match m.switchTime with
  |some j=>some j
  |none=>if m.crossed=true/\ready D (λj=>xs[j]?.getD 0) m.xs.length then some m.xs.length else none;let act:=if stop.isSome then onRows F predict z else scaled D K xs;⟨m.signs,xs,F,act,m.crossed||decide (τ<=‖v‖),stop⟩
def localPlay(K:Pol n)(h:List (Vec n)):=(h.drop 1).foldl (localStep D K) ⟨λ_=>1,[0],prior n D,scaled D K [0],false,none⟩
def extend(K:Pol n):Pol n:=λh=>let m:=localPlay D K h;signed m.signs m.u
def localLaw (K:Pol n):Option NN->Pol n|none=>scaled D K|some s=>switchAt D (scaled D K) s
def magnitude(x:Vec n):=max 1 ‖x‖
def J₀(n:NN):=4*((n:RR)+1)*(n.factorial:RR)^2
def K₀(n:NN):=2*J₀ n
def capAlpha(n:NN):=let L:=(n:RR)+1;let B:=(n.factorial:RR)*(L^n)^n;max (8*n*B) (2*J₀ n*L^(n+2))
def capDelta(n:NN):=min (1/(2*(1+n*K₀ n)*n.factorial)) (1/(4*((n:RR)+1)*n.factorial))
def normalized(x:NN->Vec n)(t:NN):Pl n:=Matrix.of λi j=>let z:=x (t+1-n+j.val);z i/magnitude z
def largeMinor(x:NN->Vec n)(t:NN):=n<=t+1/\capDelta n<=|(normalized x t).det|
def hit(x:NN->Vec n)(s:NN):=largeMinor x s/\∀j<s,¬largeMinor x j
def available(x:NN->Vec n)(t:NN):Finset NN:=(Finset.range t).filter λj=>t<=j+n+1/\∀l∈Finset.Icc j t,K₀ n/D<‖x l‖
def capOk(x:NN->Vec n)(t:NN)(a:NN->RR):=(∀j∉available D x t,a j=0)/\∀j∈available D x t,|a j|<=capAlpha n*D^(t-j)
def capCost(x:NN->Vec n)(t:NN)(a:NN->RR):=let I:=available D x t;D*(∑i,|x t i-∑j∈I,a j*x j i|)+∑j∈I,|a j|
def capDual(x:NN->Vec n)(t:NN)(d:Vec n):=dot d (x t)-∑j∈available D x t,capAlpha n*D^(t-j)*max (|dot d (x j)|-1) 0
def minimizesCap(x:NN->Vec n)(t:NN)(a:NN->RR):=capOk D x t a/\∀b,capOk D x t b->capCost D x t a<=capCost D x t b
def takeCap(x:NN->Vec n)(t:NN):=if h:∃a,minimizesCap D x t a then Classical.choose h else 0
def capped(n:NN)(D:RR):Pol n:=fromRule λo z=>let t:=o.length;let x:=λj:NN=>(o[j]?.map Observation.regressor).getD z;if∃s≤t,largeMinor x s then onRows (posterior (prior n D) o) predict z else-∑j∈available D x t,takeCap D x t j•(o[j]?.map Observation.residual).getD 0
def bordered(A:Pl n)(w d z:Vec n):Pl (n+1):=Matrix.of λi j=>if hi:i.val<n then if hj:j.val<n then A ⟨_,hi⟩ ⟨_,hj⟩else w ⟨_,hi⟩else if hj:j.val<n then d ⟨_,hj⟩else-dot d z
def levelSet(Q:Set (Vec n))(l:Vec n→ₗ[RR] RR)(t:RR):={x∈Q|l x=t}
def halfDiff(S:Set (Vec n)):={z | ∃x∈S,∃y∈S,z=(1/2:RR)•(x-y)}
def halfCross(x y:Vec 3):Vec 3:=![(x 1*y 2-x 2*y 1)/2,(x 2*y 0-x 0*y 2)/2,(x 0*y 1-x 1*y 0)/2]
def transferZero(w:SD):=2*w.p*((z.e:RR)*w.k*w.a z*w.x-z.ε*w.u*w.y-w.k*w.p*w.s)
def sectionAux(w:SD)(col:NN):Option RR:=let p:=w.p;let k:=w.k;let q:=w.q;let R:=sectionRadius z w z.row;let J:=2*p-q*(w.x+w.y-2*p);let extra:List RR:=if z.family=.large then[2+2*p-w.x-w.y,J,k*p*J]else if z.family=.wide/\z.special=false then[2*k*p^2*w.b*(2+4/p-2*q/p^2-R),2*k*p*w.b*(6-R)]else[];if col=0 then some 0 else if col=1 then none else extra[col-2]?
def magIn(N:ZZ)(x:ZI)(u:RR):=0<=x.lo/\holdsI N x u
def rayIn(N:ZZ)(v:Ray)(x:Pt):=onRay v.pos x/\magIn N v.x |x 0|/\magIn N v.y |x 1|
def directRay(N:ZZ)(v:Ray)(x:Pt):=rayIn N v x/\0<=x 0/\x 1=(if v.pos then|x 1| else-|x 1|)
namespace Target
macro "thm " n:ident ":" t:term : command => `(theorem $n : $t := sorry)
thm histories:∀n,1<=n->∀D,0<=D->∀F:Rs n,good D F->∀(x:Vec n) (K:Pol n) (h:List (Vec n)),h.head?=some x->(populated (rowsAt F K h)↔realizes F x K h)/\(∀A:Pl n,fits (rowsAt F K h) A↔fits F A/\∃w:No n,legal w/\path K A w x (h.length-1)=h)/\(populated (rowsAt F K h)->good D (rowsAt F K h))/\∀z:Vec n,rowsAt F K (h++[z])=update (rowsAt F K h) (lastState h) (z-K h)
thm onePlant:∀n,1<=n->∀D,0<=D->∀F:Rs n,good D F->∀(x:Vec n)(K:Pol n)(v:NN->Vec n),v 0=x->((∀t,populated (rowsAt F K (segment v t)))↔∃(A:Pl n) (w:No n),fits F A/\legal w/\∀t,path K A w x t=segment v t)
thm compile:∀n,∀(R:List (Observation n)->Vec n->Vec n) (h:List (Vec n)),fromRule R h=R (past (fromRule R) h) (lastState h)
thm midpointActions:∀n,1<=n->∀D,0<=D->∀(A:Pl n)(w:No n),fits (prior n D) A->legal w->∀t,let run:=λK:Pol n=>path K A w 0 t;(∀K:Pol n,good D (rowsAt (prior n D) K (run K))/\fits (rowsAt (prior n D) K (run K)) A)/\(let K:=functional n D;K (run K)=predict (rowsAt (prior n D) K (run K)) (lastState (run K)))/\(let K:=coefficient n D;K (run K)=coefficients (rowsAt (prior n D) K (run K)) (lastState (run K)))/\(let K:=recent n D;let F:=posterior (prior n D) ((past K (run K)).drop (t-n));good D F/\fits F A/\K (run K)=predict F (lastState (run K)))
thm pair:∀n,1<=n->∀D,0<=D->∀o:List (Observation n),let F:=posterior (prior n D) o;populated F->∀(i:Fin n)(x:Vec n),(∀m d:Vec n,(m+d∈F i/\m-d∈F i)↔(∀j,|m j|+|d j|<=D)/\∀r∈o,|r.residual i-dot m r.regressor|+|dot d r.regressor|<=1)/\evals (F i) x=Set.Icc (sInf (evals (F i) x)) (sSup (evals (F i) x))/\IsGreatest {v:RR | ∃m d:Vec n,m+d∈F i/\m-d∈F i/\v=|dot d x|} (rad (evals (F i) x))
thm values:∀n,1<=n->∀D,0<=D->Nonempty (Pol n)/\(∃A,fits (prior n D) A)/\(∃w:No n,legal w)/\V n 0 D=0/\V n 1 D=1/\Monotone (λT=>V n T D)/\(∀T,V n T D<=gamma n D/\V n T D≠⊤)/\1<=gamma n D/\gamma n D≠⊤/\(∀K:Pol n,peak D K=⨆T,through D K T)/\(D=0->gamma n D=1/\peak D (λ_:List (Vec n)=>0)=1)
thm scalar:∀D,0<=D->gamma 1 D=ofReal (1+D)/\peak D (functional 1 D)=gamma 1 D/\peak D (coefficient 1 D)=gamma 1 D
thm fixedBounds:∀n:NN,2<=n->∀D:RR,0<=D->ofReal (1+n*D^n+lowerExtra D*D^(n-1))<=V n (n+1) D/\V n (n+1) D<=gamma n D/\gamma n D<=peak D (functional n D)/\peak D (functional n D)<=ofReal (poly n D)/\peak D (recent n D)<=ofReal (poly n D)
thm fixedLimits:(∀n,2<=n->∃c:RR,common n c/\IsAlgebraic ℚ c/\(n:RR)<=c/\c<=H (n+1)/2)/\common 2 2/\common 3 8/\∃c:RR,common 4 c/\16<=c/\c<=24
thm fixedOrder:∀n,2<=n->∃b B:RR,0<b/\0<B/\∀ᶠ D in atTop,ofReal (b*D^n)<=gamma n D/\gamma n D<=peak D (functional n D)/\peak D (functional n D)<=ofReal (B*D^n)
thm joint:∃b B:RR,0<b/\0<B/\∀n:NN,1<=n->∀D:RR,0<=D->let a:=(n:RR)*D;let s:=Real.sqrt n;let g:=(gamma n D).toReal;let l:=Real.log g;gamma n D≠⊤/\1<=g/\(0<=a/\a<=1->within b B l a)/\(1<=a/\a<=s->within b B l (a^2))/\(s<=a->within b B l (n*(1+Real.log (a/s))))/\(Real.sqrt (Real.exp 1*n)<=a->1+Real.exp (-3*(n:RR))*Real.sqrt n.factorial*D^n<=g/\g<=s*((n:RR)+1)^2*(s*D)^n)
thm horizonComparison:∀n,2<=n->∃d₀:RR,0<d₀/\∀D,d₀<=D->let N:=horizon n;let ρ:=1+factor n/D;V n N D<=gamma n D/\gamma n D<=ofReal ρ*V n N D/\gamma n D≠⊤/\((∃K:Pol n,through D K N=V n N D/\(‖K [0]‖<=1\/ρ<=‖K [0]‖))->gamma n D=V n N D)
thm effectiveLimit:∃compute:NN->RootCode,Computable compute/\∀n,2<=n->∃c:RR,common n c/\IsAlgebraic ℚ c/\specifies (compute n) c
thm bellman:∀n,1<=n->∀D,0<=D->∀F:Rs n,good D F->∀x:Vec n,(observations F x).Nonempty/\IsCompact (observations F x)/\(∀y,y∈observations F x↔∃(A:Pl n) (w:Vec n),fits F A/\‖w‖<=1/\y=A*ᵥ x+w)/\(∀y∈observations F x,good D (update F x y))/\value F x 0=ofReal ‖x‖/\∀k,value F x (k+1)=max (ofReal ‖x‖) (⨅u,worst k F x u)/\(∃u,worst k F x u=⨅v,worst k F x v)/\(∀u,worst k F x u≠⊤/\∃y∈observations F x,worst k F x u=value (update F x y) (u+y) k)/\value F x k≠⊤/\(∃K,cost F x K k=value F x k)
thm continuity:∀n,1<=n->∀D,0<=D->∀F:Rs n,good D F->∀(x u:Vec n)(Fs:NN->Rs n)(xs us:NN->Vec n),(∀j,good D (Fs j))->rowLimit Fs F->Tendsto xs atTop (𝓝 x)->Tendsto us atTop (𝓝 u)->∀k,Tendsto (λj=>(value (Fs j) (xs j) k).toReal) atTop (𝓝 (value F x k).toReal)/\Tendsto (λj=>(worst k (Fs j) (xs j) (us j)).toReal) atTop (𝓝 (worst k F x u).toReal)
thm increase:∀n,1<=n->∀D,0<=D->∀F:Rs n,good D F->∀x:Vec n,Monotone (value F x)/\(∀G:Rs n,good D G->(∀i,F i⊆G i)->∀k,value F x k<=value G x k)/\allValue F x≠⊤/\(⨆k,value F x k)=allValue F x/\Tendsto (λk=>(value F x k).toReal) atTop (𝓝 (allValue F x).toReal)
thm actions:∀n,1<=n->∀D,0<=D->∀F:Rs n,good D F->∀x:Vec n,∀L:RR,(allValue F x).toReal<=L->feasibleFirst F x L=safeFirst F x L/\(safeFirst F x L).Nonempty/\IsCompact (safeFirst F x L)
thm selector:∀n,1<=n->∀D,0<=D->∃σ:Rs n->Vec n->Vec n,(∀(F:Rs n),good D F->∀x:Vec n,lexFirst (safeFirst F x (allValue F x).toReal) (σ F x)/\allCost F x (stationary σ F)=allValue F x/\∀y∈observations F x,allValue (update F x y) (σ F x+y)<=allValue F x)/\peak D (stationary σ (prior n D))=gamma n D
thm quantifiers:∀n,1<=n->∀(T:NN)(D L:RR),0<=D->0<=L->(V n T D<=ofReal L↔game D L n T 0 [] [])
thm eliminate:∃E G:(NN×NN)->SignFormula,Computable E/\Computable G/\∀n,1<=n->∀(T:NN)(D L:RR),(holds (E (n,T)) D L↔0<=D/\0<=L/\game D L n T 0 [] [])/\(holds (G (n,T)) D L↔0<D/\V n T D≠⊤/\L=(V n T D).toReal/D^n)
thm tameLevels:∀n,2<=n->let f:=λD:RR=>(V n (horizon n) D).toReal/D^n;(∃B:RR,∀D,1<=D->|f D|<=B)/\∀q:ℚ,(∀ᶠ D in atTop,(q:RR)<=f D)\/(∀ᶠ D in atTop,f D<(q:RR))
thm finiteLeading:∃compute:NN->RootCode,Computable compute/\∀n,2<=n->∃c:RR,Tendsto (λD:RR=>(V n (horizon n) D).toReal/D^n) atTop (𝓝 c)/\IsAlgebraic ℚ c/\specifies (compute n) c
thm plane:0<threshold/\cubic threshold=0/\(∀d:RR,0<d->cubic d=0->d=threshold)/\∀D,0<=D->V 2 3 D=ofReal (P D)/\gamma 2 D=ofReal (P D)/\(∃K:Pol 2,K [0]=0/\through D K 3=V 2 3 D/\peak D K=gamma 2 D)/\peak D (functional 2 D)=ofReal (passivePeak D)/\(peak D (coefficient 2 D)=ofReal (P D)↔D<=threshold)/\(threshold<D->ofReal (P D)<peak D (coefficient 2 D))
thm firstActions:∀D,0<=D->∀u:Pt,((∃K:Pol 2,K [0]=u/\through D K 3=V 2 3 D)↔allowedFirst D u)/\((∃K:Pol 2,K [0]=u/\peak D K=gamma 2 D)↔allowedFirst D u)
thm planeAttack:∀D,0<=D->∀K:Pol 2,∃(A:Pl 2) (w:No 2) (t:NN),fits (prior 2 D) A/\legal w/\t<=3/\P D<=‖state K A w 0 t‖/\(¬allowedFirst D (K [0])->P D<‖state K A w 0 t‖)
thm start:∀D,0<D->D<1/2->∀u:Pt,allowedFirst D u->let K:Pol 2:=fromRule λo x=>if o=[]then u else onRows (posterior (prior 2 D) o) coefficients x;through D K 3=ofReal (P D)/\peak D K=ofReal (P D)
thm oneCorrection:∀D,threshold<D->D<=4/3->let K:=corrected D;K [0]=0/\peak D K=gamma 2 D/\peak D K=ofReal (P D)/\∀(A:Pl 2)(w:No 2),fits (prior 2 D) A->legal w->(differences D K A w).Subsingleton/\∀(t:NN)(i:F2),let h:=path K A w 0 t;let o:=past K h;let z:=lastState h;let F:=rowsAt (prior 2 D) K h;fits F A/\K h i=coefficients F z i-if ¬already D o/\fires D o z i then shift D (previous o) z i else 0
thm storage:∀D,0<=D->let K:=online D (boundedStep D);K [0]=0/\retained D (boundedStep D)/\through D K 3=V 2 3 D/\peak D K=gamma 2 D/\peak D K=ofReal (P D)/\retained D recordStep/\peak D (online D recordStep)=ofReal (passivePeak D)
thm branches:∀D,0<=D->let works:=λr=>retained D r/\peak D (online D r)=ofReal (P D);(D<=4/3->works (smallStep D))/\(4/3<=D/\D<=2->works (mediumStep D))/\(2<=D->works (largeStep D))
thm maximal:H 0=1/\H 1=1/\H 2=2/\H 3=4/\H 4=16/\H 5=48/\∀k,(∀A:Pl k,fits (prior k 1) A->|A.det|<=H k)/\(∃A:Pl k,(∀i j,|A i j|=1)/\|A.det|=H k)/\1<=H k/\H k<=(Real.sqrt k)^k/\(1<=k->2*H k<=H (k+1))
thm window:∀n,1<=n->∀(d x:NN->Vec n)(R:NN->RR),(∀i≤n,0<R (i+1))->R (n+1)=∑j∈Finset.range (n+1),(block d x R j).det
thm windowBound:∀n,1<=n->∀D,0<=D->∀(d x:NN->Vec n)(R:NN->RR),respects D d x R->(∀j≤n,let k:=n-j;|(block d x R j).det|<=(n.choose k:RR)*H (k+1)*H k*D^k)/\R (n+1)<=poly n D/\(∀v:Vec n,v≠0->(∀i≤n,|dot (d i) v|<=1)->|(block d x R 0).det|<=H (n+1)*H n*D^(n-1)/‖v‖)
thm witnesses:∀n,1<=n->∀D,0<=D->∀K:Pol n,(K=functional n D\/K=recent n D)->∀(A:Pl n)(w:No n),fits (prior n D) A->legal w->let x:=state K A w 0;∀i,∃d:Vec n,‖d‖<=D/\dot d (x i)=max 1 ‖x (i+1)‖-1/\∀j< i,(K=functional n D\/i-n<=j)->|dot d (x j)|<=1
thm cofactors:∀n,2<=n->∀D,0<=D->∀K:Pol n,∃(A:Pl n) (w:No n),fits (prior n D) A/\legal w/\1+n*D^n+lowerExtra D*D^(n-1)<=‖state K A w 0 (n+1)‖
thm augmented:∀n,2<=n->∃C:RR,0<C/\∀ᶠ D in atTop,∃K:Pol n,peak D K<=ofReal (H (n+1)/2*D^n+C*D^(n-1))
thm lowDimensions:∀D,0<=D->ofReal (1+8*D^3+lowerExtra D*D^2+D)<=V 3 4 D/\(∀K:Pol 3,‖K [0]‖<=2->ofReal (1+8*D^3+4*D^2+2*D)<=through D K 4)/\ofReal (1+D+D^2+D^3+16*D^4)<=V 4 5 D
thm waitingTime:∀n,2<=n->∀ᶠ D in atTop,∀x:NN->Vec n,(∀j≤horizon n,‖x j‖<=2*poly n D)->∀t,(t=1\/t=2)->∃s,t<s/\s<=horizon n/\ready D x s
thm stop:∀n,2<=n->∀ᶠ D in atTop,∀(K:Pol n)(A:Pl n)(w:No n),fits (prior n D) A->legal w->let x:=state K A w 0;∀s,(∃t<s,factor n/D<=‖x t‖)->ready D x s->∀i,s< i->‖state (switchAt D K s) A w 0 i‖<=D^n
thm nonextension:∀D,2<=D->∃K:Pol 2,K [0]=0/\through D K 9=V 2 9 D/\V 2 9 D=gamma 2 D/\∀K':Pol 2,(∀h:List Pt,1<=h.length->h.length<=9->K' h=K h)->ofReal (1+D*P D)<=through D K' 10/\gamma 2 D<peak D K'
thm reciprocals:∀n,1<=n->∀D,0<=D->∀m T:NN,1<=m->m^n<=T->(V n T D).toReal⁻¹-2*n*D/m<=(gamma n D).toReal⁻¹/\(gamma n D).toReal⁻¹<=(V n T D).toReal⁻¹
thm energy:∀n:NN,1<=n->∀D:RR,0<=D->let a:=(n:RR)*D;let K:=leastEnergy n D;Summable (bTerm a)/\peak D K<=ofReal (min (Real.sqrt n*budget n a) (min (1+a*budget n a) (1+a*∑' k,bTerm a k)))/\∀(A:Pl n)(w:No n),fits (prior n D) A->legal w->let F:=λt=>rowsAt (prior n D) K (path K A w 0 t);let M:=λt=>leastMatrix (F t);(∀t,∃! B,projects (F t) B)/\(∀T:NN,(∑t∈Finset.range T,sqFrob (M (t+1)-M t))<=sqFrob A)/\sqFrob A<=a^2
thm dimension:∀n:NN,1<=n->∀D:RR,0<=D->ofReal (1+Real.exp (-3*(n:RR))*Real.sqrt n.factorial*D^n)<=gamma n D/\(∀k:NN,1<=k->k<=n->gamma k (((n/k:NN):RR)*D)<=gamma n D)/\ofReal (1+n*D)<=gamma n D/\(∀E,D<=E->gamma n D<=gamma n E)
thm treeSound:∀(α:Type)(step:α->Decision α)(bad:α->Prop),conserves step bad->∀k c,verifyTree step k c=true->¬bad c
thm sharding:∀(α:Type)(step:α->Decision α)(b k:NN)(c:α),verifyTree step k c=true↔∃pending,frontier step b k c=some pending/\∀a∈pending,verifyTree step a.1 a.2=true
thm outward:∀p d:ZZ,0<d->(p/d)*d<=p/\p<(p/d+1)*d/\(up p d-1)*d<p/\p<=up p d*d
thm integerSplit:∀n,∀(N:ZZ) (w:Fin (n+1)->ZZ) (c l r:Cell (n+1)),0<N->subcell c c->bisectI w c=.branch l r->subcell c l/\subcell c r/\∀x,inCell N c x↔inCell N l x\/inCell N r x
thm mixTrees:∀i:Fin 12,verifyTree (mixNode i) 120 (mixRoot i)=true
thm termTrees:∀i:Fin 32,verifyTree (termNode i) 144 (termRoot i)=true
thm slab:∀(L z:Pt)(C A B e:RR),0<=A->0<=B->0<=e->(sliced z C A B e).Nonempty->let m:=A*|L 0|+B*|L 1|;IsGreatest (evals (sliced z C A B e) L) (axisSupport L z C e A (axisSupport L z C e B m 0) 1)
thm eliminations:∀(L v z f:Pt)(A B m h low ε:RR),|ε|=1->|f 0|<=A->|f 1|<=B->|dot f z|<=m->|dot f v|<=h->low<=dot f v->(∀t∈([(L 0,v 0,B),(L 1,v 1,A),(cross L z,cross v z,m)]:List (RR×RR×RR)),t.2.1≠0->ε*t.1/t.2.1<=0->ε*dot f L<=(t.2.2*|cross L v|-low*|t.1|)/|t.2.1|)/\(cross v z≠0->|dot f L|<=(|cross L z| *h+|cross L v| *m)/|cross v z|)/\|f 0| *|cross v z|<=h*|z 1|+m*|v 1|/\|f 1| *|cross v z|<=h*|z 0|+m*|v 0|
thm mixEntry:∀d p,mixDomain d p->∃i:Fin 12,i.val/4=d/\mixSign i p/\inCell mScale (mixRoot i) (mixCoords p)
thm mixLocal:∀(i:Fin 12)(p:Mix),(∀c,mixBad i p c->∃b,mixContract i c=some b/\mixBad i p b)/\conserves (mixNode i) (mixBad i p)
thm mixed:∀d p,mixDomain d p->mixGoal p
thm mixSelection:∀D z v x p l a b F,atSwitch D z v x p l a b F->∃d,mixDomain d (switchPoint D z v p l a b F)
thm mixUse:∀D z v x p l a b F,atSwitch D z v x p l a b F->mixGoal (switchPoint D z v p l a b F)->|D*dot (planePair a b) x|<=P D-1
thm mixAxis:∀d p,mixDomain d p->0<p.b->let g:=|dot (planePair p.a p.b) p.z|;let e:=1-p.b;p.a*(p.F-2*g+2*e+2*e*g/p.b)<=e*(p.q+2*(1-g))->mixGoal p
thm laterBounds:∀d h,termDomain d h->h.a<=1/\h.b<=1/\h.g<=1/\h.r<=h.q/\h.s/2<=h.F/\|h.v 0|<=1+(1-h.a/2)*|h.z 0|+(1-h.b/2)*|h.z 1|-3*h.g/2/\|h.v 1|<=1+oneNorm h.z/\(d≠2->|h.v 0|<=1+(1-h.a)*|h.z 0|+(1-h.b)*|h.z 1|-h.g)/\|dev h.next 0 h.p h.x|<=h.F-h.s/2/\|dev h.next 1 h.l h.x|<=h.G
thm terminalUse:∀d h y,termDomain d h->lastSurvival h y->termGoal h->|(1/h.q)*dot h.dir y|<=P (1/h.q)-1
thm laterWidths:∀d h,termDomain d h->h.g<=widthZ h 0/\h.r<=widthV h 0/\|h.x 0|<=h.q+radiusV h 0-2*h.r/\|h.x 1|<=h.q+radiusV h 1/\|dot (h.p-h.u) h.v|/2<=widthV h 0-h.r/2/\|dot (h.l-h.k) h.v|/2<=widthV h 1/\(d≠2->(∀i,radiusV h i=measuredRad h.v h.z |h.v i|)/\|h.x 0|<=h.q-h.r+biasBound h.v h.z |h.v 0| h.a h.b h.g)
thm terminalPair:∀d h,termDomain d h->pairedWitness h .star h.p h.u h.r h.F/\pairedWitness h .second h.l h.k 0 h.G
thm actual:∀d h,termDomain d h->(∀i,difference h i⊆relaxed h i/\∀L∈[h.v,h.x],∀f∈difference h i,|dot f L|<=beta d h i L)/\radiusV h 0<=beta d h .first h.v/\radiusV h 1<=beta d h .second h.v/\|h.x 0|<=h.q-3*h.r/2+beta d h .star h.v/\h.F<=beta d h .star h.x/\h.G<=beta d h .second h.x
thm termEntry:∀d h,termDomain d h->∃i:Fin 32,i.val/8=d/\termSign i h/\inCell tScale (termRoot i) (termCoords h)
thm termLocal:∀(i:Fin 32)(h:Later),(∀c,termBad i h c->∃b,termContract i c=some b/\termBad i h b)/\conserves (termNode i) (termBad i h)
thm terminal:∀d h,termDomain d h->termGoal h
thm reflections:∀D,0<D->∀F x A,centerBlock F x A->spanBound D (F 0)->(∀M,parallelBox M (F 0)->‖x 3‖<=1+3*|M.det|+3*D)/\(∃M,parallelBox M (F 0)/\|M.det|=D^2)/\(∀z y:Pt,0<‖z‖->(∀i,∀r∈F 0 i,|dot r z-y i|<=1)->∃M,parallelBox M (F 0)/\|M.det|=D/‖z‖)
thm passive:∀D,0<D->(∀F x A,centerBlock F x A->spanBound D (F 0)->‖x 3‖<=passivePeak D)/\∀ε:RR,0<ε->ε<min 1 (min (1/(2*D)) (1/(2*D^2)))->∃(A:Pl 2) (w:No 2),fits (prior 2 D) A/\legal w/\(let x:=state (functional 2 D) A w 0;x 1=![ε,ε]/\x 2=![1,1-2*D*ε]/\x 3=![-1-D+4*D^2*ε,1+2*D-2*D^2*ε]/\passivePeak D-6*D^3*ε<=‖x 4‖)
thm completeSwitch:∀(large:Bool)(D:RR),(if large then 2<=D else 4/3<=D/\D<=2)->let K:=completePolicy large D;K [0]=0/\peak D K=ofReal (P D)/\∀A w,fits (prior 2 D) A->legal w->∀t,fits (completeBook large D (path K A w 0 t)).F A
thm hulls:∀r:Run,r.valid->∀k l,k<=l->l<=k+3->(∀j∈Set.Icc k l,(r.atTime j).phase=.centering)->(∀j∈Set.Icc k l,fits (r.hull j l) r.A/\(r.atTime j).u=predict (r.hull j l) (r.x j)/\∀i,IsCompact (r.hull j l i)/\Convex RR (r.hull j l i)/\evals (r.hull j l i) (r.x j)=evals ((r.atTime j).F i) (r.x j))/\(∀i,∃c:Pt,∀f∈r.hull k l i,f-c∈box 2 r.D)/\(∀j∈Set.Ico k l,∀i,r.hull (j+1) l i⊆update (r.hull j l) (r.x j) (r.x (j+1)-(r.atTime j).u) i)
thm switchBounds:∀r:Run,r.valid->∀t,(r.large=false->∀l,t+2<=l->r.untilState t l->‖r.x l‖<=P r.D)/\(r.large=true->r.untilState t (t+3)->(r.atTime (t-1)).phase=.waiting->‖r.Z t‖<2->‖r.x (t+3)‖<=P r.D)
thm toMixed:∀r:Run,r.valid->r.large=false->∀t,r.untilState t (t+2)->∀i,∀f∈(r.atTime (t+1)).F i,∀g∈(r.atTime (t+1)).F i,∃ε p l a b F,signs ε/\(let R:=frame i ε;atSwitch r.D (R (r.Z t)) (R (r.x t)) (R (r.x (t+1))) p l a b F/\|dot (f-g) (r.x (t+1))|/2=|r.D*dot (planePair a b) (R (r.x (t+1)))|)
thm toTerminal:∀r:Run,r.valid->∀t j,t<=j->r.untilState t (j+3)->(if r.large then j=t/\(r.atTime (t-1)).phase=.waiting/\‖r.Z t‖<2 else ‖r.Z j‖<=3/(2-1/r.D))->∀i,∀f∈(r.atTime (j+2)).F i,∀g∈(r.atTime (j+2)).F i,∃ε d h,signs ε/\termDomain d h/\(d=3↔r.large=true)/\(let R:=frame i ε;h.q=1/r.D/\h.z=R (r.Z j)/\h.v=R (r.x j)/\h.x=h.q•R (r.x (j+1))/\lastSurvival h (R (r.x (j+2)))/\|dot (f-g) (r.x (j+2))|/2=|r.D*dot h.dir (R (r.x (j+2)))|)
thm lateBlock:∀r:Run,r.valid->∀t j,t<=j->r.untilState t (j+3)->3/(2-1/r.D)<=‖r.Z j‖->‖r.x (j+3)‖<=1+3*r.D^2/‖r.Z j‖+3*r.D/\1+3*r.D^2/‖r.Z j‖+3*r.D<=P r.D
thm rationalSplit:∀n,∀(w:Fin (n+1)->ℚ) (c l r:QBox (n+1)),underBox c c->qSplit w c=.branch l r->underBox c l/\underBox c r/\∀x,inQ c x↔inQ l x\/inQ r x
thm quadratic:∀x y a:ℚ,0<=x->0<=y->0<=a->IsGreatest ((λu:RR=>u*(x-y*u)) '' Set.Icc 0 (a:RR)) (quadraticQ x y a:RR)
thm highTree:verifyTree highNode 126 highRoot=true
thm lowTrees:∀e,verifyTree (lowNode e) 126 (lowRoot e)=true
thm coeffData:∀p:Tr,p.ready->|p.a*p.s-p.b*p.v|<=1/p.D/\p.U<=1/p.D+p.f*p.s+p.e*p.v-2*max (p.a*p.s) (p.b*p.v)/\p.V<=1/p.D+p.r/\p.r<=p.G*p.v+p.H*p.s/\p.s<=1+p.L-2*max (p.f*p.m) (p.e*p.nMag)/\(let G₀:=p.radAt (p.t-1) p.j p.j;let H₀:=p.radAt (p.t-1) p.j p.i;p.v<=1+G₀*p.nMag+H₀*p.m-2*max (p.G*p.nMag) (p.H*p.m))/\(1/2<=p.e->p.s<=phi (p.D*(1/p.e-p.f)))/\(p.e<1/2->1/2<=p.f->p.s<=phi (p.D*(2-p.f))+p.D*P p.D*(1-2*p.e))/\(0<p.nMag->0<p.v->(1/2<=p.a\/oriented p.D p.pre p.z (p.radAt p.t) p.i)->∀σ:RR,|σ|=1->let b:=p.z p.i*p.z p.j*(p.D*p.pre p.j);let gain₀:=if 1/2<=p.a/\b*(p.D*p.pre p.i)<0 then(2*p.a-1)*p.s else 0;σ*(p.after p.i/p.D)<=1/p.D+(1+p.L-2*p.a*p.m+σ*sign b*p.s)*p.v/(2*p.nMag)-max 0 (p.b*p.v-p.a*p.s)-gain₀)
thm highCorner:∀p:Tr,p.ready->p.high->p.e*p.v<=3/4+p.f*p.s->(p.s<=1\/249/250<=min p.f p.e)->p.htest
thm lowCorner:1233/1000<threshold/\threshold<617/500/\cubic threshold=0/\∀p:Tr,p.ready->¬p.high->p.D<=threshold->6/5<=min p.m p.nMag->max p.m p.nMag<=5/4->49/50<=p.a->33/10<=p.v->p.W (1/threshold)<=(2+2/threshold)/p.a-1/threshold
thm slopeBounds:∀p:Tr,p.ready->(p.high->(p.e*p.v<=3/4+p.f*p.s->p.htest)->(3/4+p.f*p.s<=p.e*p.v->p.e*p.r-(2-p.e)*(p.e*p.v-p.f*p.s)<=2/\(p.e+(3/4+p.f*p.s)/p.v)*(3/4+p.r)<=7)->p.excess<=0)/\(¬p.high->∀q:RR,0<q->q<=1/p.D->let K:=p.e*p.v;0<p.a/\0<p.v/\p.excess<=p.a*(p.W q+q)-2-2*q-(2-p.a-p.b)*(1/p.D-q)/\p.W q<=K+(1-2*p.a)*p.s+p.R q*min p.s (K/p.a)/\p.W q<=p.f*p.s+K/\(1/2<=p.a->0<p.nMag->p.W q<=p.R q*p.s+p.v/(2*p.nMag)*(1+p.L-2*p.a*p.m+p.s)+max 0 (p.R q/p.a-1)*max 0 (K-p.a*p.s)))
thm interval:∀p:Tr,p.ready->0<p.excess->p.remedy
thm highEntry:∀p:Tr,p.ready->p.high->inQ highRoot (highPoint p)
thm highLocal:∀c reason,underBox highRoot c->highLeaf c=some reason->∀p:Tr,p.ready->p.high->inQ c (highPoint p)->p.excess<=0
thm lowEntry:∀ext p,lowCase ext p->0<p.excess->inQ (lowRoot ext) (lowPoint p)
thm lowLocal:∀ext c reason,underBox (lowRoot ext) c->lowLeaf ext c=some reason->∀p:Tr,lowCase ext p->inQ c (lowPoint p)->0<p.excess->reason=.correction/\ext=true/\p.remedy
thm coeffTrace:∀D,0<D->D<=4/3->∀A w,fits (prior 2 D) A->legal w->∀b t,(makeTape D A w b false).trace t
thm afterTrigger:∀D,0<D->D<=4/3->∀A w,fits (prior 2 D) A->legal w->∀b,let r:=makeTape D A w b false;let u:=makeTape D A w b true;(∀j,(∀l<j,∀i,¬r.event l i)->r.invariant j/\r.x j=u.x j/\r.F j=u.F j)/\∀t i,r.first t i->u.F (t+1)=r.F (t+1)/\u.x (t+1)=r.x (t+1)-shift D (r.x (t-1)) (r.x t) i•axis i/\∀j,t<j->u.later j i
thm coeffAttack:∀D,1<D->let q:=min D ((1+Real.sqrt 3)/2);let L:=P D+D*((4*q^2-2*q)*D-2*q-2)/(1+4*q);(threshold<D->P D<L)/\((1+Real.sqrt 3)/2<=D->L=1+(3-Real.sqrt 3)*D+(1+Real.sqrt 3)*D^2)/\∃A w,fits (prior 2 D) A/\legal w/\L<=‖state (coefficient 2 D) A w 0 4‖
thm cones:∀d (planes:List (HVec (d+1))),(∃z:Vec (d+1),z (Fin.last d)=1/\(∀i:Fin d,0<z i.castSucc/\z i.castSucc<1)/\∀f∈planes,f≠0->0<onForm f z)->∀x:Vec (d+1),x (Fin.last d)=1->(∀i:Fin d,x i.castSucc∈Set.Icc (0:RR) 1)->(∀f∈planes,0<=onForm f x)->∃cell,clipAll (startCube d) planes=some cell/\∃s∈StatePeaks.cones cell,positiveLast s/\represents s x
thm simplexSplit:∀d (s:Simplex (d+1)),positiveLast s->∀i j,i≠j->let (l,r):=splitEdge s i j;positiveLast l/\positiveLast r/\∀x,represents s x↔represents l x\/represents r x
thm sparse:∀d (p q:SP d) (x:Vec d),(p+q).value x=p.value x+q.value x/\(p-q).value x=p.value x-q.value x/\(p*q).value x=p.value x*q.value x/\(∀i,(SP.coord i).value x=x i)/\(∀k:ZZ,(SP.byInt k p).value x=k*p.value x)/\(∀(s:Simplex d)(f:HVec d),(linearSP s f).value x=∑j,x j*(hdProd f (s j):RR))/\(p.nonneg=true->(∀i,0<=x i)->0<=p.value x)/\(p.cubeCheck=true->(∀i,x i∈Set.Icc (0:RR) 1)->0<=p.value x)
thm pivotTrees:∀c,∀ep∈endpoints c,∀s∈pivotRoots c ep,∀j,verifyTree (pivotNode c ep j) 4 s=true
thm positiveTable:∀k:PlusKey,k.used=true->(positiveForm k).cubeCheck=true
thm ratio:∀b:Probe,b.data->(|b.z b.i|<=1->b.aim 0)/\(1<=|b.z 0|->|b.z 1|<=|b.z 0|->|b.s|<=1/2->b.aim (clip (b.x 0/b.z 0)))
thm gains:∀(b:Probe)(D:RR),(b.data->4/3<=D->D<=2->waitTest D b.z b.x->|b.s|<=1/D->∀w',b.survives D w'->|D*dot b.d (b.second D 0 w')|<=P D-1)/\(b.exitData D->let l:=gain b.z b.x;b.aim l/\∀w',b.survives D w'->|D*dot b.d (b.second D l w')|<=P D-1)
thm translated:∀(D:RR)(z v:Pt),2<=D->‖z‖<=D->1<‖v‖->¬nowTest D z v->let c:=translation z v;(∀i,dot (c i) v=gain z v*v i)/\(∀i,∀f∈single z v i,f-c i∈box 2 1)/\∀(H:Pl 2)(w:Pt),fits (single z v) H->‖w‖<=1->‖D•(H*ᵥ v-gain z v•v)+w‖<=P D
thm pivotEntry:∀c ep x,pivotDomain c ep x->∃s∈pivotRoots c ep,positiveLast s/\represents s x
thm pivotLocal:∀c ep j (s:Simplex 4) w,(∀i,0<=w i)->let x:=λi=>∑l,w l*(s l i:RR);(pivotForm c ep SP.coord j).value x=(pivotForm c ep (inputs s) j).value w/\(positiveLast s->verifyTree (pivotNode c ep j) 4 s=true->0<=(pivotForm c ep SP.coord j).value x)
thm pivotReduction:∀b:Probe,b.data->1<=|b.z 0|->|b.z 1|<=|b.z 0|->|b.s|<=1/2->¬b.aim (clip (b.x 0/b.z 0))->∃c ep x j,pivotDomain c ep x/\(pivotForm c ep SP.coord j).value x<0
thm positiveReduction:∀(b:Probe)(D:RR),b.exitData D->(1<=‖b.z‖->b.aim (clip (b.x (dominant b.z)/b.z (dominant b.z))))->(|b.z b.i|<=1->b.aim 0)->¬b.aim (gain b.z b.x)->∃(k:PlusKey) (x:Vec 4),k.used=true/\(k.short=true↔‖b.z‖<=2)/\(∀i,x i∈Set.Icc (0:RR) 1)/\(positiveForm k).value x<0
thm sectionTrees:∀z,(sectionRoots z).length>0/\∀root∈sectionRoots z,∃w,checkSection z root 8 root.vertices w=true
thm sectionEntry:∀z w,sectionDomain z w->∃root∈sectionRoots z,coveredSection z root w
thm sectionLocal:∀z root s m w,sectionDomain z w->coveredSection z root w->positiveLast s->represents s w.base->sectionLeaf z root s m=true->0<=sectionGap z w m.alternate
thm sectionSound:∀z root w,sectionDomain z w->coveredSection z root w->∀proof,checkSection z root 8 root.vertices proof=true->sectionGoal z w
thm sectionPositive:∀z w,sectionDomain z w->sectionGoal z w
thm firstLoss:∀b:Sw,b.valid->0<‖b.Z‖/\(b.ν=2->2+2*b.D<b.R b.i)/\(∀loss,loss<=b.distance->0<=b.gap loss->b.prediction)
thm allSections:∀b:Sw,b.valid->b.prediction
thm sections:∀D Z V E,picked D Z V E->∀c A w,fits (physical D c E) A->‖w‖<=1->let F:=physical D c E;let u:=predict F V;let W:=A*ᵥ V+u+w;let G:=update F V (W-u);fits G A/\∀i,rad (evals (G i) W)<=P D-1
thm toSection:∀b:Sw,b.valid->let j:=dominant b.Z;b.Z (other j)≠0->∃z w,sectionDomain z w/\(z.row=0↔b.i=j)/\(z.ν:RR)=b.ν/\w.q=1/b.D/\w.p=1/‖b.Z‖/\w.k=w.p*|b.Z (other j)|/\w.x=w.p*|b.V j|/\w.y=w.p*|b.V (other j)|/\w.a z=|b.d j|/\w.b=|b.d (other j)|/\w.v=w.p*|dot b.d b.Z|/\|w.s|=|dot b.d b.V|/\sectionRadius z w 0=b.R j/\sectionRadius z w 1=b.R (other j)/\∀alt:Bool,(alt=true->z.allowAlt=true)->sectionLoss z w alt<=b.distance/\sectionGap z w alt=b.gap (sectionLoss z w alt)
thm sectionZero:∀b:Sw,b.valid->let j:=dominant b.Z;b.Z (other j)=0->let p:=1/‖b.Z‖;b.D<=‖b.Z‖/\zeroLoss b<=b.distance/\(∀i,b.R i=p*|b.V j| *min 1 ((1+p-p*|b.V i|)/(2*p))+|b.V (other j)|)/\∃(z:NN->SK) (u:NN->SD),(∀k,sectionDomain (z k) (u k)/\(u k).p=p/\(u k).q=1/b.D/\∀alt:Bool,(alt=true->(z k).allowAlt=true)->sectionGap (z k) (u k) alt<=relaxedGap (z k) (u k))/\Tendsto (λk=>(u k).k) atTop (𝓝 0)/\Tendsto (λk=>relaxedGap (z k) (u k)) atTop (𝓝 (b.gap (zeroLoss b)))
thm beforeSwitch:∀r:Run,r.valid->∀j,let m:=r.atTime j;(r.large=false/\m.phase=.waiting)\/(r.large=true/\m.phase=.delayed)->let y:=r.x (j+1);let E:=update m.F (r.x j) (y-m.u);‖y‖<=P r.D/\fits E r.A/\∀i,rad (evals (E i) y)<=P r.D-1
thm largeSelection:∀r:Run,r.valid->r.large=true->∀t,r.switch t->let m:=r.atTime t;let v:=r.x t;let y:=r.x (t+1);(∃E c,picked r.D (r.Z t) v E/\m.F=physical r.D c E)/\fits m.F r.A/\m.u=predict m.F v/\‖y‖<=P r.D/\(1<‖y‖->(r.atTime (t+1)).F=update m.F v (y-m.u))/\(r.untilState t (t+2)->‖r.x (t+2)‖<=P r.D)
thm marginal:∀k,∀C:Set (RR×Euclid k),IsClosed C->Convex RR C->let f:=sectionMass C;(∀x y t:RR,0<t->t<1->(f x)^(1-t)*(f y)^t<=f ((1-t)*x+t*y))/\((∀v∈C,-v∈C)->(∀x:RR,f (-x)=f x)/\∀x y:RR,|x|<=|y|->f y<=f x)
thm slabMass:∀m N:NN,∀U:Euclid m→ₗᵢ[RR] Euclid N,Real.exp (-(m:RR)/17)<=(normalLaw m).real {q | ∀i,|U q i|<=2}
thm slice:∀m k:NN,∀F:Set (Euclid m×Euclid k),IsCompact F->let V₀:=((normalLaw m).prod (normalLaw k)).real F;0<V₀->∀(U:Submodule RR (Euclid m)) (b:Euclid m) (p:NN),let l:=Module.finrank RR U;0<p->Even p->p+2<=l->∃q,0<sectionMass F q/\Real.sqrt ((l:RR)/Real.exp 1)*(V₀/sectionMass F q)^(1/(p:RR))<=‖U.starProjection (q+b)‖
thm gaussianCompletion:∀n,1<=n->∀D,0<=D->∀K:Pol n,∃(A:Pl n) (w:No n),fits (prior n D) A/\legal w/\(∀s,1<=s->s<n->w s=0)/\1+Real.exp (-3*(n:RR))*Real.sqrt n.factorial*D^n<=‖state K A w 0 (n+1)‖
thm groupPolicy:∀n k:NN,1<=k->k<=n->∀D,0<=D->∀K:Pol n,∃L:Pol k,∀(B:Pl k)(w:No k),fits (prior k (((n/k:NN):RR)*D)) B->legal w->let A:=groupPlant n B;let v:=λt=>replicateGroups n (w t);fits (prior n D) A/\legal v/\∀t,path L B w 0 t=(path K A v 0 t).map (groupMean k)/\L (path L B w 0 t)=groupMean k (K (path K A v 0 t))/\‖state L B w 0 t‖<=‖state K A v 0 t‖
thm feedback:∀n,(∀U:Dated n,dated (undated U)=U)/\∀K:Pol n,(∀h:List (Vec n),h≠[]->undated (dated K) h=K h)/\∀(A:Pl n)(w:No n)(x:Vec n)(t:NN),path (undated (dated K)) A w x t=path K A w x t
thm slabLimits:∀n,1<=n->∀D,0<=D->∀(F:Rs n)(x:Vec n)(Fs:NN->Rs n)(xs:NN->Vec n),good D F->(∀j,good D (Fs j))->rowLimit Fs F->Tendsto xs atTop (𝓝 x)->(∀ys:NN->Vec n,(∀j,ys j∈observations (Fs j) (xs j))->∃(φ:NN->NN) (y:Vec n) (G:Rs n),StrictMono φ/\Tendsto (ys∘φ) atTop (𝓝 y)/\y∈observations F x/\rowLimit (λj=>update (Fs (φ j)) (xs (φ j)) (ys (φ j))) G/\good D G/\(∀i,G i⊆update F x y i))/\∀y∈observations F x,∃ys:NN->Vec n,Tendsto ys atTop (𝓝 y)/\(∀j,ys j∈observations (Fs j) (xs j))/\rowLimit (λj=>update (Fs j) (xs j) (ys j)) (update F x y)
thm stateBound:∀n,1<=n->∀D,0<=D->∀F:Rs n,good D F->∀x:Vec n,(∃A,fits F A)/\ofReal ‖x‖<=allValue F x/\∃K:Pol n,allCost F x K<=ofReal (max 1 ‖x‖*poly n D)
thm segmentReplay:∀n,2<=n->∀D,0<D->factor n/D<=1->∀(K:Pol n)(A:Pl n)(w:No n),fits (prior n D) A->legal w->∀t,let h:=path (extend D K) A w 0 t;let m:=localPlay D K h;let L:=localLaw D K m.switchTime;let B:=conjugate m.signs A;(∀i,|m.signs i|=1)/\lastState m.xs=signed m.signs (lastState h)/\m.u=L m.xs/\m.F=rowsAt (prior n D) L m.xs/\fits m.F B/\(∃v:No n,legal v/\path L B v 0 (m.xs.length-1)=m.xs)/\∀s,m.switchTime=some s->let x:=λj:NN=>m.xs[j]?.getD 0;s<m.xs.length/\(∃j<s,factor n/D<=‖x j‖)/\ready D x s
thm extension:∀n,2<=n->∀ᶠ D in atTop,∀K:Pol n,through D K (horizon n)=V n (horizon n) D->peak D (extend D K)<=ofReal (prefixScale D K)*V n (horizon n) D
thm capDuality:∀n,2<=n->∀D,0<D->∀(x:NN->Vec n)(t:NN),minimizesCap D x t (takeCap D x t)/\IsGreatest {b:RR | ∃d∈box n D,b=capDual D x t d} (capCost D x t (takeCap D x t))
thm cappedRows:∀n,2<=n->∀D,1<=D->∀(A:Pl n)(w:No n),fits (prior n D) A->legal w->let K:=capped n D;let x:=state K A w 0;∀t,let R:=magnitude (x (t+1));let F:=rowsAt (prior n D) K (path K A w 0 t);R<=1+n*D*‖x t‖/\1+n*D*‖x t‖<=((n:RR)+1)*D*magnitude (x t)/\∃d:Vec n,‖d‖<=D/\dot d (x t)=R-1/\(∀j∈available D x t,|dot d (x j)|<=1+R/(capAlpha n*D^(t-j)))/\((∃s≤t,largeMinor x s)->(∀j<t,|dot d (x j)|<=1)/\∃i,∃f∈F i,∃g∈F i,∃r∈Set.Icc (0:RR) 1,d=(r/2)•(f-g))
thm whereSwitch:∀n,2<=n->∀ᶠ D in atTop,∀(A:Pl n)(w:No n),fits (prior n D) A->legal w->let K:=capped n D;let x:=state K A w 0;∀t,D^n<=magnitude (x (t+n+1))->K (path K A w 0 t)=0/\∃s,(s=t+n-1\/s=t+n)/\hit x s/\∀i,t<=i->i<s->∀j∈available D x i,t<=j
thm augmentedExpansion:∀n,2<=n->∃C:RR,0<C/\∀ᶠ D in atTop,∀(A:Pl n)(w:No n),fits (prior n D) A->legal w->let K:=capped n D;let x:=state K A w 0;∀t,D^n<=magnitude (x (t+n+1))->∀s,(s=t+n-1\/s=t+n)->hit x s->∀B:Pl n,fits (rowsAt (prior n D) K (path K A w 0 s)) B->∀d:Vec n,‖d‖<=D->(∀j<n,|dot d (x (t+j))|<=1)->let w₀:=x (t+1)-K (path K A w 0 t)-B*ᵥ x t;let last:=if s=t+n then x (t+n)else B*ᵥ x (t+n-1);‖w₀‖<=1/\|dot d last-(-1)^n*(bordered B w₀ d (x t)).det|<=C*D^(n-1)
thm leadingPolicy:∀n,2<=n->∃C:RR,0<C/\∀ᶠ D in atTop,peak D (capped n D)<=ofReal (H (n+1)/2*D^n+C*D^(n-1))
thm offCenter:∀n,∀(V₀:Finset (Vec n)) (l:Vec n→ₗ[RR] RR) (t:RR),let Q:=convexHull RR (V₀:Set (Vec n));(∀v∈Q,-v∈Q)->(∀v∈V₀,|t|<=|l v|)->halfDiff (levelSet Q l t)=levelSet Q l 0
thm fourPair:∀D,0<D->∀K:Pol 4,∃(A:Pl 4) (w:No 4),fits (prior 4 D) A/\legal w/\(let F:=rowsAt (prior 4 D) K (path K A w 0 4);∃i,∃d∈halfDiff (F i),D+D^2+D^3+16*D^4<=|dot d (state K A w 0 4)|)
thm signDet:∀k,1<=k->∀M:Pl k,(∀i j,|M i j|=1)->∃z:ZZ,M.det=2^(k-1)*(z:RR)
thm threeRate:∃C:RR,0<C/\∀ᶠ D in atTop,gamma 3 D≠⊤/\|(gamma 3 D).toReal-8*D^3|<=C*D^2
thm cornerCommands:∀D,0<D->∀K:Pol 2,K [0]=0->through D K 3=V 2 3 D->∀x:Pt,(∀i,|x i|=1)->let u:=K [0,x];(∃a:RR,u=a•x)/\∀(i:F2)(σ:RR),|σ|=1->let y:Pt:=λj=>σ*x j*(if i=j then 1 else-(1+2*D));K [0,x,u+y] i=0
thm thirdState:∀D,0<=D->through D (functional 2 D) 3=ofReal (P D)/\∀x v:Pt,‖x‖<=1->populated (update (prior 2 D) x v)->‖v‖<=1+2*D/\∀i,rad (evals (update (prior 2 D) x v i) v)<=P D-1
thm crossBound:∀P₀ B U Q V₀:Vec 3,0<=B 2->P₀+B∈box 3 1->P₀-B∈box 3 1->U∈box 3 1->Q∈box 3 1->V₀∈box 3 1->let K:=halfCross (P₀-U) B;let L:=halfCross (Q-V₀) B;let T:=dot L U-dot K Q+L 2*(P₀ 2-B 2*U 2)-K 2*Q 2;|T|+|K 0|+|K 1|+|L 0|+|L 1|<=6
thm recorded:∀D,0<=D->∀(A:Pl 2)(w:No 2),fits (prior 2 D) A->legal w->let K:=online D recordStep;let x:=state K A w 0;let F:=λj=>readRows (memory D recordStep (path K A w 0 j)).files;(∀j≤3,F j=rowsAt (prior 2 D) K (path K A w 0 j)/\x j=state (functional 2 D) A w 0 j/\K (path K A w 0 j)=functional 2 D (path (functional 2 D) A w 0 j))/\∀j,let U:=λl i=>convexHull RR (⋃ k∈Set.Icc (j+l) (j+2),F k i);centerBlock U (λl=>x (j+l)) A/\spanBound D (U 0)
thm toProbe:∀r:Run,r.valid->∀j,let m:=r.atTime j;((r.large=false/\m.phase=.waiting)\/(r.large=true/\m.phase=.delayed))->let y:=r.x (j+1);let E:=update m.F (r.x j) (y-m.u);∀i,∀f∈E i,∀g∈E i,∃(ε:Pt) (b:Probe) (w':Pt) (l:RR),signs ε/\b.i=i/\(b.z=signed ε (r.Z j)\/b.z=0)/\b.x=signed ε (r.x j)/\b.data/\|b.s|<=1/r.D/\b.survives r.D w'/\signed ε y=b.second r.D l w'/\(r.large=false->waitTest r.D b.z b.x/\l=0)/\(r.large=true->b.exitData r.D/\l=gain b.z b.x)/\|dot (f-g) y|/2=|r.D*dot b.d (b.second r.D l w')|
thm transfer:∀z w,sectionDomain z w->transferZero z w=0/\w.p*w.a z*w.η z=(z.e:RR)*z.τ*(w.k*w.p*w.s-z.σ*z.ε*w.v*w.y)/\w.p*w.b*w.η z=(z.τ:RR)*(w.p*w.s-z.σ*w.v*w.x)/\∀col g,sectionAux z w col=some g->g<=0
thm interpolate:∀z root s m w,sectionDomain z w->coveredSection z root w->positiveLast s->represents s w.base->sectionLeaf z root s m=true->(m.alternate=true->z.allowAlt=true)/\0<m.dDen/\0<m.zDen/\0<=m.zNum/\∃g,sectionAux z w m.column=some g/\0<=2*w.k*w.p*sectionGap z w m.alternate+((m.dNum:RR)/m.dDen)*transferZero z w+((m.zNum:RR)/m.zDen)*g
thm twoCandidates:∀x y l g v c:ℚ,0<=x->0<=y->0<=l->l<=g->0<=v->IsGreatest ((λz:RR=>min (c:RR) (z*x+y/max 1 (z+v))) '' Set.Icc (l:RR) (g:RR)) (twoEnds x y l g v c:RR)
thm projectionCuts:∀(N:ZZ)(p:Ray)(A B:ZI)(z:Pt)(a b:RR)(r:ZZ),0<N->rayIn N p z->magIn N A a->magIn N B b->(N:RR)*|dot (planePair a b) z|<=r->holdsI N (projectionI N A B p r) |dot (planePair a b) z|/\∃t C E,contractI N p A B r=some (t,C,E)/\rayIn N t z/\magIn N C a/\magIn N E b
thm determinantCuts:∀(N d:ZZ)(v z:Ray)(V₀ Z:Pt)(A B:ZI)(a b:RR)(r g:ZZ),0<N->(d=N\/d=1)->directRay N v V₀->directRay N z Z->magIn N A a->magIn N B b->(N:RR)*|dot (planePair a b) V₀|<=r->(N:RR)*|dot (planePair a b) Z|<=g->let det:=crossI (N/d) v z;holdsI (N*d) det (cross V₀ Z)/\holdsI (N*d) (tightenI d v z A B r g det) (cross V₀ Z)
thm measuredCuts:∀(fine:Bool)(N:ZZ)(v z:Ray)(V₀ Z:Pt)(det C:ZI)(c:RR)(A B e:ZZ),0<N->directRay N v V₀->directRay N z Z->holdsI N C c->0<=A->0<=B->0<=e->let d:=if fine then N else 1;magIn (N*d) det |cross V₀ Z|->let a:=(A:RR)/N;let b:=(B:RR)/N;let h:=(e:RR)/N;(fine=false->a*|V₀ 0|+b*|V₀ 1|<=50)->(sliced Z c a b h).Nonempty->holdsI N (measuredI fine N v z det C A B e) (supportAt V₀ Z c a b h)/\(N:RR)*supportAt V₀ Z 0 a b h<=slabBound N d v z det.hi e A B
thm mixAcceptance:∀d p,mixDomain d p->∀(A B g:ZI)(f h r q:ZZ),let N:=mScale;magIn N A p.a->magIn N B p.b->A.hi<=N->B.hi<=N->magIn N g |dot (planePair p.a p.b) p.z|->g.hi<=N->(N:RR)*p.F<=f->(N:RR)*p.G<=h->(r:RR)<=N*|dot (planePair p.a p.b) p.v|->0<=q->(q:RR)<=N*p.q->mixPass A B f h r q g=true->mixGoal p
thm termAcceptance:∀d h,termDomain d h->∀(A B:ZI)(f g s q:ZZ),let N:=tScale;magIn N A h.a->magIn N B h.b->A.hi<=N->B.hi<=N->(N:RR)*h.F<=f->(N:RR)*h.G<=g->(s:RR)<=N*h.s->0<=q->(q:RR)<=N*h.q->termPass A B q s f g=true->termGoal h
thm reverse:∀d h,termDomain d h->¬termGoal h->∀(z v x:Ray)(A B q:ZI)(s f g q₂ h₁ m:ZZ),let N:=tScale;rayIn N z h.z->rayIn N v h.v->rayIn N x h.x->magIn N A h.a->magIn N B h.b->A.hi<=N->B.hi<=N->holdsI N q h.q->N/4<=q.lo->(s:RR)<=N*h.s->(N:RR)*h.s<=q₂->(N:RR)*h.r<=h₁->(N:RR)*h.g<=m->(N:RR)*h.F<=f->(N:RR)*h.G<=g->∃c,reverseCuts z v x A B q s f g q₂ h₁ m=some c/\inCell N c (termCoords h)/\subcell ![z.x,z.y,v.x,v.y,x.x,x.y,A,B,q] c
