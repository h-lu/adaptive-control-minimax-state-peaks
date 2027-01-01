module

public import PeakReview.PlanarProof.CurveCheck

/-!
FarRange enclosure, leaves 56317 through 58247 of 58247.
Each natural literal stores five-bit instructions in preorder, low bits first.
A branch consumes both children. Each terminal requires its exact leaf check.
-/

@[expose] public section

namespace StatePeaks.Proof.PlanarProof.FarRangeTree
open StatePeaks.Proof.CorrectionProof

set_option maxHeartbeats 12000000
set_option maxRecDepth 16384

theorem check_llrlrllrlrllllllrll : ((((((((((((((((((((curveJob true).l 0).l 2).r 1).l 1).r 2).l 0).l 1).r 0).l 4).r 3).l 3).l 2).l 0).l 4).l 3).l 1).r 2).l 1).l 4).ok := by
  apply Job.checked _ 15 0x8411023a0473810209ce441d04008e701ce12210410408420202944510c88420202a02410d080a08812100420244200820407390e7204e70a0a3208e738447384e720827380e7204e518007384e8204e701ce0080a521443201084010800005400e7094e101400290a329442188e721ce439c81020e738405400a320c48420273810242081020a320c474010142024408e709ce72004739c0239ce010427384e7084a520ca51a02518888404e709ce1014a22150110ca50946410ce7020e021d044082811ce7090e701ce1084e70946039c27014473810239c00094a4190e5020a3094821800142100014a2288684010802108000000950828c0128885288a2190a51a04840028284a3014a220860
  decide +kernel

theorem check_llrlrllrlrllllllrlr : ((((((((((((((((((((curveJob true).l 0).l 2).r 1).l 1).r 2).l 0).l 1).r 0).l 4).r 3).l 3).l 2).l 0).l 4).l 3).l 1).r 2).l 1).r 4).ok := by
  apply Job.checked _ 13 0x7404e738028110e70a04739c4139c073a00220508088803a02840488121044208142088410084102001ce139ce71040739c0139c2739c201088439ce71048739c0439c0739c20204e709d0121ce13a0443a0473850220402205080a1080802840508404804202840401208e7380e221ce701c4401ce7090e709ce13808239c2739c2221ce039c270104139c07384e021ce1380e73882738404081083a02520ce5200a218887384e701ce139c02090e84048239c27380e709c0121ce70904039c4739c2221ce1380e811ce10104739c0039c473802439c4701ce0408e70808209ce1380e709c473840439c2711ce101ce1388e71008102101410e80a1012004408060
  decide +kernel

theorem check_llrlrllrlrllllllrl : (((((((((((((((((((curveJob true).l 0).l 2).r 1).l 1).r 2).l 0).l 1).r 0).l 4).r 3).l 3).l 2).l 0).l 4).l 3).l 1).r 2).l 1).ok :=
  Job.join _ 4 check_llrlrllrlrllllllrll check_llrlrllrlrllllllrlr

theorem check_llrlrllrlrllllllrr : (((((((((((((((((((curveJob true).l 0).l 2).r 1).l 1).r 2).l 0).l 1).r 0).l 4).r 3).l 3).l 2).l 0).l 4).l 3).l 1).r 2).r 1).ok := by
  apply Job.checked _ 13 0x1ce139ce009d01111083a0204088739c0139c0738407410e701c000a04401ce701ce0080e711ce73802439ce028c8001ce739c22010e701ce7004e709ce00888739c0139c0701464000243a02839c00421080808121ce7004e70a0a321ca441461010021810738905288623948511068405013a0280a0473850139c080800039ce129c20014a22888519ce70140028ca411ce139c2739c01014a418107384e708005290a219464420884050441460014a21882342028400e70a08042001014a22886402104410a54140028c2510c44
  decide +kernel

theorem check_llrlrllrlrllllllr : ((((((((((((((((((curveJob true).l 0).l 2).r 1).l 1).r 2).l 0).l 1).r 0).l 4).r 3).l 3).l 2).l 0).l 4).l 3).l 1).r 2).ok :=
  Job.join _ 1 check_llrlrllrlrllllllrl check_llrlrllrlrllllllrr

theorem check_llrlrllrlrlllllr : (((((((((((((((((curveJob true).l 0).l 2).r 1).l 1).r 2).l 0).l 1).r 0).l 4).r 3).l 3).l 2).l 0).l 4).l 3).r 1).ok := by
  apply Job.checked _ 10 0x1ce7208e7388873a04411ce7004e739ce100427380e238804000e7214a340885290a429068410a510c4828c44420884200029002
  decide +kernel

theorem check_llrlrllrlrllllr : ((((((((((((((((curveJob true).l 0).l 2).r 1).l 1).r 2).l 0).l 1).r 0).l 4).r 3).l 3).l 2).l 0).l 4).r 3).ok := by
  apply Job.checked _ 6 0x21082210808400420881204442002
  decide +kernel

theorem check_llrlrllrlrlllr : (((((((((((((((curveJob true).l 0).l 2).r 1).l 1).r 2).l 0).l 1).r 0).l 4).r 3).l 3).l 2).l 0).r 4).ok := by
  apply Job.checked _ 10 0x1ce140908404273a0414088139c0739c081102739c073800439d0239d022008739ce70048739ce009004005084200120820
  decide +kernel

theorem check_llrlrllrlrllr : ((((((((((((((curveJob true).l 0).l 2).r 1).l 1).r 2).l 0).l 1).r 0).l 4).r 3).l 3).l 2).r 0).ok := by
  apply Job.checked _ 7 0x739d0208508208e721ce239c8421d0442084121044104841044
  decide +kernel

theorem check_llrlrllrlrlrllllllll : (((((((((((((((((((((curveJob true).l 0).l 2).r 1).l 1).r 2).l 0).l 1).r 0).l 4).r 3).l 3).r 2).l 0).l 4).l 1).l 0).l 2).l 3).l 1).l 4).ok := by
  apply Job.checked _ 13 0x7388e7094a4190e721ce139ce0090473850239c87390e52084529063208e73840529067384e7384022948321ce139c2439ce009ce709463208e73804739c0209ce439c873900239c87390e738080104a520c6039c8739c800a1013a0284048011ce7088a73804739c02080a5214852908328ca5214a4290a2288441904039ce021ce039ce02088739c0439ce021ce039c44088e721ce439c81020e709ce70804739c2028c831104739c202948728ce7004a310ce701ce701045290a429484190e73840839c2820047384e7384044210000887390e709ce70888239ce121ce0384e711ce00904139ce021ce039ce011045284a42948419ce139c0439c2738407380e519082080e709ce038407384e73804738420214a419ce139c2139ce011ce009ce0080a5214a4214a220d0840101014e728001288651904418801
  decide +kernel

theorem check_llrlrllrlrlrlllllllr : (((((((((((((((((((((curveJob true).l 0).l 2).r 1).l 1).r 2).l 0).l 1).r 0).l 4).r 3).l 3).r 2).l 0).l 4).l 1).l 0).l 2).l 3).l 1).r 4).ok := by
  apply Job.checked _ 10 0x1ce139ce72084439ce021ce139c07380e709044104e711ce12948321ce739c41010e709ce139ce10084739c2239c2739c22294831808411ce7088e709ce701c20110e739ce010087380e73808209ce7080e7384a3190e721ce70902739c2439c8139ce021ce40800220820
  decide +kernel

theorem check_llrlrllrlrlrlllllll : ((((((((((((((((((((curveJob true).l 0).l 2).r 1).l 1).r 2).l 0).l 1).r 0).l 4).r 3).l 3).r 2).l 0).l 4).l 1).l 0).l 2).l 3).l 1).ok :=
  Job.join _ 4 check_llrlrllrlrlrllllllll check_llrlrllrlrlrlllllllr

theorem check_llrlrllrlrlrllllllr : ((((((((((((((((((((curveJob true).l 0).l 2).r 1).l 1).r 2).l 0).l 1).r 0).l 4).r 3).l 3).r 2).l 0).l 4).l 1).l 0).l 2).l 3).r 1).ok := by
  apply Job.checked _ 13 0x1ce139c2739ce40844439c4739c4209ce128ce7094a419ce52906439ce428c67388e73800408442200e738487384e73844439c4739c22204052906739c2739ce0200402948339c8739c2239ce121ce139c24100052906439c2739c0411ce7200e709ca320887390e721ce4088a521ce139c8739c04080a520ca310ce721ce409ce7080e811d0209045290a5210a51106400444
  decide +kernel

theorem check_llrlrllrlrlrllllll : (((((((((((((((((((curveJob true).l 0).l 2).r 1).l 1).r 2).l 0).l 1).r 0).l 4).r 3).l 3).r 2).l 0).l 4).l 1).l 0).l 2).l 3).ok :=
  Job.join _ 1 check_llrlrllrlrlrlllllll check_llrlrllrlrlrllllllr

theorem check_llrlrllrlrlrlllllr : (((((((((((((((((((curveJob true).l 0).l 2).r 1).l 1).r 2).l 0).l 1).r 0).l 4).r 3).l 3).r 2).l 0).l 4).l 1).l 0).l 2).r 3).ok := by
  apply Job.checked _ 6 0x1ce439d02208e709ce7004874010142024110e7384084202011ce7200e82050820881
  decide +kernel

theorem check_llrlrllrlrlrlllll : ((((((((((((((((((curveJob true).l 0).l 2).r 1).l 1).r 2).l 0).l 1).r 0).l 4).r 3).l 3).r 2).l 0).l 4).l 1).l 0).l 2).ok :=
  Job.join _ 3 check_llrlrllrlrlrllllll check_llrlrllrlrlrlllllr

theorem check_llrlrllrlrlrllllr : ((((((((((((((((((curveJob true).l 0).l 2).r 1).l 1).r 2).l 0).l 1).r 0).l 4).r 3).l 3).r 2).l 0).l 4).l 1).l 0).r 2).ok := by
  apply Job.checked _ 8 0x7384a52146339ce4114a429484190e73840739ce1014a418c4739ce1008a739c20114e7088a521463214a418c81
  decide +kernel

theorem check_llrlrllrlrlrllll : (((((((((((((((((curveJob true).l 0).l 2).r 1).l 1).r 2).l 0).l 1).r 0).l 4).r 3).l 3).r 2).l 0).l 4).l 1).l 0).ok :=
  Job.join _ 2 check_llrlrllrlrlrlllll check_llrlrllrlrlrllllr

theorem check_llrlrllrlrlrlllr : (((((((((((((((((curveJob true).l 0).l 2).r 1).l 1).r 2).l 0).l 1).r 0).l 4).r 3).l 3).r 2).l 0).l 4).l 1).r 0).ok := by
  apply Job.checked _ 11 0x1ce7208e721ce738481110e738827384e709ce73842011027390e721ce7110823a00811ce7110e738807384e739040208e701ce708087380e73844039c47384e7380820104118482
  decide +kernel

theorem check_llrlrllrlrlrlll : ((((((((((((((((curveJob true).l 0).l 2).r 1).l 1).r 2).l 0).l 1).r 0).l 4).r 3).l 3).r 2).l 0).l 4).l 1).ok :=
  Job.join _ 0 check_llrlrllrlrlrllll check_llrlrllrlrlrlllr

theorem check_llrlrllrlrlrllr : ((((((((((((((((curveJob true).l 0).l 2).r 1).l 1).r 2).l 0).l 1).r 0).l 4).r 3).l 3).r 2).l 0).l 4).r 1).ok := by
  apply Job.checked _ 8 0x7388e52906439ce411ce439ce4208473a042394e221ce7110e739082114a418c82
  decide +kernel

theorem check_llrlrllrlrlrll : (((((((((((((((curveJob true).l 0).l 2).r 1).l 1).r 2).l 0).l 1).r 0).l 4).r 3).l 3).r 2).l 0).l 4).ok :=
  Job.join _ 1 check_llrlrllrlrlrlll check_llrlrllrlrlrllr

theorem check_llrlrllrlrlrlr : (((((((((((((((curveJob true).l 0).l 2).r 1).l 1).r 2).l 0).l 1).r 0).l 4).r 3).l 3).r 2).l 0).r 4).ok := by
  apply Job.checked _ 10 0x739ce70804039ce72044739ce70044439c27384e709ce739c201100220401
  decide +kernel

theorem check_llrlrllrlrlrl : ((((((((((((((curveJob true).l 0).l 2).r 1).l 1).r 2).l 0).l 1).r 0).l 4).r 3).l 3).r 2).l 0).ok :=
  Job.join _ 4 check_llrlrllrlrlrll check_llrlrllrlrlrlr

theorem check_llrlrllrlrlrr : ((((((((((((((curveJob true).l 0).l 2).r 1).l 1).r 2).l 0).l 1).r 0).l 4).r 3).l 3).r 2).r 0).ok := by
  apply Job.checked _ 7 0x739ce0084e73888739c8439c87390e73888220844
  decide +kernel

theorem check_llrlrllrlrlr : (((((((((((((curveJob true).l 0).l 2).r 1).l 1).r 2).l 0).l 1).r 0).l 4).r 3).l 3).r 2).ok :=
  Job.join _ 0 check_llrlrllrlrlrl check_llrlrllrlrlrr

theorem check_llrlrllrlrr : ((((((((((((curveJob true).l 0).l 2).r 1).l 1).r 2).l 0).l 1).r 0).l 4).r 3).r 3).ok := by
  apply Job.checked _ 4 0x1d0239c88410444208841082
  decide +kernel

theorem check_llrlrllrr : ((((((((((curveJob true).l 0).l 2).r 1).l 1).r 2).l 0).l 1).r 0).r 4).ok := by
  apply Job.checked _ 10 0x1ce141d080048239ce70104739c243a028404e83802020820294a5190852906519ce439ce72088139ce70808739c2039ce70844739c0139c020102011463
  decide +kernel

theorem check_llrlrlr : ((((((((curveJob true).l 0).l 2).r 1).l 1).r 2).l 0).r 1).ok := by
  apply Job.checked _ 12 0x1ce73800239c47388e73888221ce7210e711ce71108239c884108841042110a521ce738400114a4294852888739ce0000a41088339c4739c41014a52106739c04408e711ce03888039ce70042528c05294642948319ce7209022948528c673804029445180a528885290652906320ca520c85294642944528c8528ca3190a520c00
  decide +kernel

theorem check_llrlrr : (((((((curveJob true).l 0).l 2).r 1).l 1).r 2).r 0).ok := by
  apply Job.checked _ 12 0x14a8220e739083210e8410e71204411ce439ce2210e812048411022088539c8439ce739c820882028ca721ce721047390e721ca4110e741c6739c010042828ca32084519060
  decide +kernel

theorem check_llrr : (((((curveJob true).l 0).l 2).r 1).r 1).ok := by
  apply Job.checked _ 9 0x73946339c8239ce2214a419ce73888739044114e5004a721ce4014a4014a42948329483190a520c0042089114c818504414a4014a32000739c07280a0000a428862
  decide +kernel

theorem check_lr : (((curveJob true).l 0).r 2).ok := by
  apply Job.checked _ 19 0x529484294a5210a52946328ca529400294a5294a31906319465280e5194e0080a509420094a528ce7380050046328ca501ca329c01014a128401214a029425080201044429485290a529464214a519063214a5190a520ca520c65194a4294a528000014a5210a7384a7004e528c673802739c20080652948419ca13946538020094a429465194a128c27280a508c2328ca5094250840239c27380e139c01014e519ce02946520ce701ce00044339c27380e100405290a4194e5080e70146728c20094e0280e70140728025014a118ca7380a508c65004a32942509421010a528005284a10040209044
  decide +kernel

theorem check_r : ((curveJob true).r 0).ok := by
  apply Job.checked _ 22 0x5294a5194a92950420ca52950419420014a520ca949443215292a083190a9484a52a083184894a5200952541063090000a1044210421060294a5094a14a405080a101460214a0294a1014a02a4a50050820c694942548004088a5094a129401294a020c6528525014a1094a5010630008229405280a82840020ca5014a0014a5014a0014642940100401204a520c4208080
  decide +kernel

end StatePeaks.Proof.PlanarProof.FarRangeTree
