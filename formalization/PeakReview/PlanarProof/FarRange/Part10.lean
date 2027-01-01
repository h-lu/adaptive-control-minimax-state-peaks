module

public import PeakReview.PlanarProof.CurveCheck

/-!
FarRange enclosure, leaves 46782 through 51551 of 58247.
Each natural literal stores five-bit instructions in preorder, low bits first.
A branch consumes both children. Each terminal requires its exact leaf check.
-/

@[expose] public section

namespace StatePeaks.Proof.PlanarProof.FarRangeTree
open StatePeaks.Proof.CorrectionProof

set_option maxHeartbeats 12000000
set_option maxRecDepth 16384

theorem check_lllrlrllrrrlrrlr : (((((((((((((((((curveJob true).l 0).l 2).l 1).r 2).l 0).r 1).l 4).l 0).r 1).r 0).r 3).l 3).r 1).r 2).l 4).r 1).ok := by
  apply Job.checked _ 15 0x1ce039c273840439c0709d0439c07080884110702080108a738047380252906739c0239c0139407094a4180a520c8739c2039ce028c6439ce111ce7088e70040739c8239c4139c2739c2411ce700820208e73848739c0239ce011ce00904139ce0214a419ce039c0139ce139c0128c6439c0528ca52106011ca520ce709ce138407380e139ce028c602082039c05284a419ce0384a520c87408e709c2039c070a100110e73804739c02014a419ce039c002948309ce039c0039ce101ca02888239ce011ce7008012942520c8311ce7090e709ce039c01208e738447384e70888029ca439c073800228c4529005284a42948420c0739c20394a1190e711ce70880739c0209ce70146339c0709ce438402208e738487380e701c24114a521ce028ce7004422948529025284a4090600904339ce0014a1394052846419ce43a04139ce0200e73808739c040004539c07088a5200a0294a3214a418ca5214a420ca5094a121ca02946339c473840139c05014a419ce7088e7100242948520ca5194852908011060
  decide +kernel

theorem check_lllrlrllrrrlrrr : ((((((((((((((((curveJob true).l 0).l 2).l 1).r 2).l 0).r 1).l 4).l 0).r 1).r 0).r 3).l 3).r 1).r 2).r 4).ok := by
  apply Job.checked _ 11 0x7384e701c2729ca310c0439c2739c2401ce039c07384e709c20110e709ce70904139ce139ce1110e711ca518c8019ce039c2739c2020820208e709ce70900739c0439c0139ce03848739c0439c810084139c2739c2411ca339c0201ce7008e70042528ca520ca528c852906529484190a739c8239c013940539c022004529424294a1204a52848318460
  decide +kernel

theorem check_lllrlrllrrrr : (((((((((((((curveJob true).l 0).l 2).l 1).r 2).l 0).r 1).l 4).l 0).r 1).r 0).r 3).r 3).ok := by
  apply Job.checked _ 4 0x82850809108284802a081
  decide +kernel

theorem check_lllrlrlrlll : ((((((((((((curveJob true).l 0).l 2).l 1).r 2).l 0).r 1).l 4).r 0).l 1).l 2).l 4).ok := by
  apply Job.checked _ 14 0x15080210141008401020a100409082204042088410010210042001420084002008ce701ce022100410a311ce139c2039c0828c4519108020881146201ce039c0442085188e701c27380e700488405042942310027380e7010e701ce0384804200841005280a2189080a104014a42942520067390e700508094a1288620042739c2239ce011ce2080e701ce1020a500c45190e739c0411ce72080739c2239ce110027380e7000e70050809462214a12906042028401010204829425120a308d0800808400a510c85280a0188e709ce70880739c20414a01946221ce7008e701c0139c073800828c442942520c084010242004420a4294231a100100a501443104e709ce101ce139ce110087380e700507380a5088642942520c08401044200822040294050144311ce139c2039c87390204146828c0828c4239c0738027385070146222100408a5094431002101463
  decide +kernel

theorem check_lllrlrlrllrll : ((((((((((((((curveJob true).l 0).l 2).l 1).r 2).l 0).r 1).l 4).r 0).l 1).l 2).r 4).l 3).l 3).ok := by
  apply Job.checked _ 1 0x14a4
  decide +kernel

theorem check_lllrlrlrllrlrl : (((((((((((((((curveJob true).l 0).l 2).l 1).r 2).l 0).r 1).l 4).r 0).l 1).l 2).r 4).l 3).r 3).l 0).ok := by
  apply Job.checked _ 11 0x1ce139c2439c2739c22200e70a047380e14202201ce0385023a047380281008739c0239ce0104e739c0411ce738042080e701c27288e700405280a21106239ce111ce7008e71048739c2239c473842519007380e708508088e701c2840101100e701ce1020474090209ce70090239c081040439c0738007380e7000e50144411ce039c0039c0738007380a410825284a4294222942220c4039c8709ce139c2401ce0409080050840008110e709ce70888739c0239ce010407384e7080a5014a00888311ce039c05190e701ce70088139c2811ce140807380e1408e701c2810087380e701ce02904239ce011ce7008013940511ce0290252940111062004e709ce438407380e7010e73804101ce039c0139ce011ce4380200a1044090820507020484010220108021000a10442001004e701c2738427380e139c2101467384e7084e701c2739c01080e709ce109ce139c2101ce0384e70840011ce139c2039c273842039c2738427384e7084004202840101014a2194a2294422146220c41
  decide +kernel

theorem check_lllrlrlrllrlrr : (((((((((((((((curveJob true).l 0).l 2).l 1).r 2).l 0).r 1).l 4).r 0).l 1).l 2).r 4).l 3).r 3).r 0).ok := by
  apply Job.checked _ 9 0x739c2439ce70904039c0739c0239c2738404104e709ce038487384e73848039ce1020a508c8211ce7090e709ce70880739c00414a5080622082039c8539027390e7204052940041ce44146118027284e701c2039c2738427384e708407384e7085080a0a34202128c6220801
  decide +kernel

theorem check_lllrlrlrllrlr : ((((((((((((((curveJob true).l 0).l 2).l 1).r 2).l 0).r 1).l 4).r 0).l 1).l 2).r 4).l 3).r 3).ok :=
  Job.join _ 0 check_lllrlrlrllrlrl check_lllrlrlrllrlrr

theorem check_lllrlrlrllrl : (((((((((((((curveJob true).l 0).l 2).l 1).r 2).l 0).r 1).l 4).r 0).l 1).l 2).r 4).l 3).ok :=
  Job.join _ 3 check_lllrlrlrllrll check_lllrlrlrllrlr

theorem check_lllrlrlrllrr : (((((((((((((curveJob true).l 0).l 2).l 1).r 2).l 0).r 1).l 4).r 0).l 1).l 2).r 4).r 3).ok := by
  apply Job.checked _ 7 0x15080210809008401080802841102420881010822104004084200042001420080210008023
  decide +kernel

theorem check_lllrlrlrllr : ((((((((((((curveJob true).l 0).l 2).l 1).r 2).l 0).r 1).l 4).r 0).l 1).l 2).r 4).ok :=
  Job.join _ 3 check_lllrlrlrllrl check_lllrlrlrllrr

theorem check_lllrlrlrll : (((((((((((curveJob true).l 0).l 2).l 1).r 2).l 0).r 1).l 4).r 0).l 1).l 2).ok :=
  Job.join _ 4 check_lllrlrlrlll check_lllrlrlrllr

theorem check_lllrlrlrlr : (((((((((((curveJob true).l 0).l 2).l 1).r 2).l 0).r 1).l 4).r 0).l 1).r 2).ok := by
  apply Job.checked _ 13 0x1ce73840029ca1004e7384a319ce139c2708047380e1384e7384e70104519ce7094620946301ce139c2039ce028ca319ce00802039c0709ce139ce1208e73840101ca139c070802739ce0208e73800139ce0384473902039c0739c2039c2738404114a439c0738027380e128c8201ce039c073808239c27384e701c2410025280a50046518ce709c2739c2239c2101ce139ce03844519ce0384a30946300404
  decide +kernel

theorem check_lllrlrlrl : ((((((((((curveJob true).l 0).l 2).l 1).r 2).l 0).r 1).l 4).r 0).l 1).ok :=
  Job.join _ 2 check_lllrlrlrll check_lllrlrlrlr

theorem check_lllrlrlrrlll : (((((((((((((curveJob true).l 0).l 2).l 1).r 2).l 0).r 1).l 4).r 0).r 1).l 2).l 3).l 3).ok := by
  apply Job.checked _ 2 0x5290a4
  decide +kernel

theorem check_lllrlrlrrllrlll : ((((((((((((((((curveJob true).l 0).l 2).l 1).r 2).l 0).r 1).l 4).r 0).r 1).l 2).l 3).r 3).l 1).l 0).l 4).ok := by
  apply Job.checked _ 14 0x1ce039c073808239ce70104139c073808739027384e709c2039c070a0a31104039ce001d0028c8528067390e701ca220028400a50944328c4439c8739c2201ce039c070900529067380e8008e738008110e738047380283940709443200e701407380a229420114652848311ce7010e7380802948339c073840739c0239c010210039c08100a508c8209ce139c2039c273840029405110a339c0738007280a2214612942511445400a328c22200a50140520d084000812100214a1288a229425114401a10040508220202942510d080146229425110052806239ce011ce701027380e701ce0208e73904101ce039ce0200e7380014210101462214a029067380e70146439c07380a32210039c0521483108e701ce039c0411ce039c0738082004e701467288a021ce028ce52002828d08004a3110a501483021051a10128c0342002414644200812100214a2280a22942511441180a500c41
  decide +kernel

theorem check_lllrlrlrrllrllrl : (((((((((((((((((curveJob true).l 0).l 2).l 1).r 2).l 0).r 1).l 4).r 0).r 1).l 2).l 3).r 3).l 1).l 0).r 4).l 1).ok := by
  apply Job.checked _ 11 0x1ce139c2039ce111ce7008e71040439c2811ce039c014202201d0239c01408e701d0221ce039c040a1011008739c0239ce0104e701ce701047380e738082080a5214a011ce02902528044188e701ce70088739c02094a119ce039ce0208e701ce039c04100e73804739c02004a508c884010142088081080a1004040439ce101ce709c0401ce7080e7380800a10442001420084202021d044082011ce7008e7004e7380473802039c0709ce038408400a508c44420880a0a508d080040220ce5014a121ca03940501027380e72804029425110e701ce500805284a220445194a1290a5088a220c40
  decide +kernel

theorem check_lllrlrlrrllrllrr : (((((((((((((((((curveJob true).l 0).l 2).l 1).r 2).l 0).r 1).l 4).r 0).r 1).l 2).l 3).r 3).l 1).l 0).r 4).r 1).ok := by
  apply Job.checked _ 13 0x7384e7080e709ce709047380e73808239ce700041010e70a04739c244202201ce70910239ce02204139c2738407384e70810828c62221044200110087384e73844039ce009ce1294251104029405214a0114a01106239c2739c2411ce73800239ce11040739c0439ce001ce139c070808239c07380e738404104e701ce021ce139c2039ce011ce00904739c2039c0739c0220820214a1294041a101409084008842024080e7384084104739c273840439c0839c004088201ce708108208e7380e70048740107384081104008d082202812100411024200140807384e73840239c27384073810801462200e709ce101ca0288e70040828ca50804439c27380e101ce7008e70040739c0039c070810801462205082840840101014a5084a2188642948529025290a520427380a4394872900139c25214a100845290a5008a220c40
  decide +kernel

theorem check_lllrlrlrrllrllr : ((((((((((((((((curveJob true).l 0).l 2).l 1).r 2).l 0).r 1).l 4).r 0).r 1).l 2).l 3).r 3).l 1).l 0).r 4).ok :=
  Job.join _ 1 check_lllrlrlrrllrllrl check_lllrlrlrrllrllrr

theorem check_lllrlrlrrllrll : (((((((((((((((curveJob true).l 0).l 2).l 1).r 2).l 0).r 1).l 4).r 0).r 1).l 2).l 3).r 3).l 1).l 0).ok :=
  Job.join _ 4 check_lllrlrlrrllrlll check_lllrlrlrrllrllr

theorem check_lllrlrlrrllrlr : (((((((((((((((curveJob true).l 0).l 2).l 1).r 2).l 0).r 1).l 4).r 0).r 1).l 2).l 3).r 3).l 1).r 0).ok := by
  apply Job.checked _ 10 0x1ce7090e738027385051888239ce70808739c2039ce709008400a31104739ce1010e701ce139ce1010874146439c2828c801082039c0739c2021ce039c240a0a500d0242008204a311ce7090e7380873902039c27390e7004084202028c851890802085284a50944028865188e709ce70880739c204146228c88405080202810105190a310404
  decide +kernel

theorem check_lllrlrlrrllrl : ((((((((((((((curveJob true).l 0).l 2).l 1).r 2).l 0).r 1).l 4).r 0).r 1).l 2).l 3).r 3).l 1).ok :=
  Job.join _ 0 check_lllrlrlrrllrll check_lllrlrlrrllrlr

theorem check_lllrlrlrrllrrll : ((((((((((((((((curveJob true).l 0).l 2).l 1).r 2).l 0).r 1).l 4).r 0).r 1).l 2).l 3).r 3).r 1).l 4).l 2).ok := by
  apply Job.checked _ 13 0x21084010808408405082050541461181080146000105401050000528864294434210028005189074008842020294251144302101420880810229405114a02882510d0802028121004048812100404a51a1000810519005284a228860004a8420a0000a328c25110a3
  decide +kernel

theorem check_lllrlrlrrllrrlrl : (((((((((((((((((curveJob true).l 0).l 2).l 1).r 2).l 0).r 1).l 4).r 0).r 1).l 2).l 3).r 3).r 1).l 4).r 2).l 3).ok := by
  apply Job.checked _ 2 0x5290a4
  decide +kernel

theorem check_lllrlrlrrllrrlrrl : ((((((((((((((((((curveJob true).l 0).l 2).l 1).r 2).l 0).r 1).l 4).r 0).r 1).l 2).l 3).r 3).r 1).l 4).r 2).r 3).l 4).ok := by
  apply Job.checked _ 15 0x1ce7388e70040739c0708020294852908739c0039ce0014a10002529065290a428885194a2288a2288e701ce0280052888129445108a329047384e73844039c27384e101ca4414a1180a3100e701c2519ce0384a50944401ce13944039ce1004a5090a3114a1290a5094812942510800080a511445110a520ca52940029445280a00802528845108e701ce0384e709ce401ce408007290e521ce029000420e800005214a0188a500ce521ca43948001ce7000a428c4139c27380e101ce029105188a311ce028ca5090a509442014a028887384e139c272888039c05194a128840294051102528460021084040042100014a028865284a2289051940510400294451144428c41
  decide +kernel

theorem check_lllrlrlrrllrrlrrrll : ((((((((((((((((((((curveJob true).l 0).l 2).l 1).r 2).l 0).r 1).l 4).r 0).r 1).l 2).l 3).r 3).r 1).l 4).r 2).r 3).r 4).l 0).l 1).ok := by
  apply Job.checked _ 12 0x1ce039ce1010e738407381051888239c2738407384e73844021ce7088e828c473882039c27380e10210028c44100e738087380e73840401ce7080e721ce70100039c0739c000210028c82104e701c27388e708407388e7084e73804739c220808739c022948339ce0104e701ce700887384e70802529064014a419ce0384e70a04239c87408e810047380e82082039c27380e1020a508c4829403110e7380873802739c0439c0101ce0384e701c20414a1288641210040507384a4180a50944342005188802942521485280a22804311ce139c2039c27384e1010e701ce009ce1384e709c20200a520ce721ce40a10411ce7010e70208239c874104101ce7088e73844039c473880142101014a1288a219005280a4280a4294251140218820
  decide +kernel

theorem check_lllrlrlrrllrrlrrrlrll : ((((((((((((((((((((((curveJob true).l 0).l 2).l 1).r 2).l 0).r 1).l 4).r 0).r 1).l 2).l 3).r 3).r 1).l 4).r 2).r 3).r 4).l 0).r 1).l 0).l 2).ok := by
  apply Job.checked _ 13 0x1ce139c273802039c2738027384e739c01200e709ce239c010040439c2739c0102100294a0094a211443208e702047400273810239c070a04039ce0020410150028d0528c01214a501441288684202028c44420284010121ce13a0443a0814202201ce7090e709ce139c20200e701ce139c24004e709ce139c273840002108284002942320867384e701c20421000146441468400a300908094a1188812948529025214a2294051044339c0739c0439c0209ce0380a339c4739027384a3005080946221ce039c07104e701ce13802519007384e701c2439ce120508008e738045290e700487384e701c2409ce0380a439c05220a31044339c2711ce101ce139c0209ce028ce701c214146220027384e7004e738020414622a0a3090e501ce138025200a3288e70a047384e0014a128887380e70010519025284a21a0a328041214a429060
  decide +kernel

theorem check_lllrlrlrrllrrlrrrlrlr : ((((((((((((((((((((((curveJob true).l 0).l 2).l 1).r 2).l 0).r 1).l 4).r 0).r 1).l 2).l 3).r 3).r 1).l 4).r 2).r 3).r 4).l 0).r 1).l 0).r 2).ok := by
  apply Job.checked _ 13 0x7384e73848239c27384e73840221ce039ce011464080e738047384e709c273840228c8739c0239ce01146409ce139c2039ce0104a7384e0114e70082428c0039ce001ce139ce100087380e73808009ce0384e709ce13840039c0739c20004e739c0001ce7001051946411ce039c273840009045290a521065284a439c05004a5214a4090e711ce001ce700827384e7080e7014652848221ce1380a52144401ce028ce701ce0008e701ca001ce03940028c44088a520c0439ce111ce409ce139ce1208e73844101ce139ce1208e73804139ce011ce7008a321ce7208a520c2021ce7208e739c24100a520ce73804739c82004e501ca021ce139c2009ce039c0039c07380a3208e73848739c240044529064004a509483
  decide +kernel

theorem check_lllrlrlrrllrrlrrrlrl : (((((((((((((((((((((curveJob true).l 0).l 2).l 1).r 2).l 0).r 1).l 4).r 0).r 1).l 2).l 3).r 3).r 1).l 4).r 2).r 3).r 4).l 0).r 1).l 0).ok :=
  Job.join _ 2 check_lllrlrlrrllrrlrrrlrll check_lllrlrlrrllrrlrrrlrlr

theorem check_lllrlrlrrllrrlrrrlrr : (((((((((((((((((((((curveJob true).l 0).l 2).l 1).r 2).l 0).r 1).l 4).r 0).r 1).l 2).l 3).r 3).r 1).l 4).r 2).r 3).r 4).l 0).r 1).r 0).ok := by
  apply Job.checked _ 10 0x1ce73904039ce700487390e7004a339ce101ce7080e7380012080439ce139c2021ce139ce1100e73844739c2239c81010012948520ce709ce239c4739c400900739ce1020a31010842000014642a00518887408e738487384e73848200107380a42942219ce0384e70a0a3201052806201027384a711ce70802029485110a511062
  decide +kernel

theorem check_lllrlrlrrllrrlrrrlr : ((((((((((((((((((((curveJob true).l 0).l 2).l 1).r 2).l 0).r 1).l 4).r 0).r 1).l 2).l 3).r 3).r 1).l 4).r 2).r 3).r 4).l 0).r 1).ok :=
  Job.join _ 0 check_lllrlrlrrllrrlrrrlrl check_lllrlrlrrllrrlrrrlrr

theorem check_lllrlrlrrllrrlrrrl : (((((((((((((((((((curveJob true).l 0).l 2).l 1).r 2).l 0).r 1).l 4).r 0).r 1).l 2).l 3).r 3).r 1).l 4).r 2).r 3).r 4).l 0).ok :=
  Job.join _ 1 check_lllrlrlrrllrrlrrrll check_lllrlrlrrllrrlrrrlr

theorem check_lllrlrlrrllrrlrrrr : (((((((((((((((((((curveJob true).l 0).l 2).l 1).r 2).l 0).r 1).l 4).r 0).r 1).l 2).l 3).r 3).r 1).l 4).r 2).r 3).r 4).r 0).ok := by
  apply Job.checked _ 8 0x1ce139ce708807384e739c0111ce139ce100820200e701ce7090e721ce009ce139c2828c4410001
  decide +kernel

theorem check_lllrlrlrrllrrlrrr : ((((((((((((((((((curveJob true).l 0).l 2).l 1).r 2).l 0).r 1).l 4).r 0).r 1).l 2).l 3).r 3).r 1).l 4).r 2).r 3).r 4).ok :=
  Job.join _ 0 check_lllrlrlrrllrrlrrrl check_lllrlrlrrllrrlrrrr

theorem check_lllrlrlrrllrrlrr : (((((((((((((((((curveJob true).l 0).l 2).l 1).r 2).l 0).r 1).l 4).r 0).r 1).l 2).l 3).r 3).r 1).l 4).r 2).r 3).ok :=
  Job.join _ 4 check_lllrlrlrrllrrlrrl check_lllrlrlrrllrrlrrr

theorem check_lllrlrlrrllrrlr : ((((((((((((((((curveJob true).l 0).l 2).l 1).r 2).l 0).r 1).l 4).r 0).r 1).l 2).l 3).r 3).r 1).l 4).r 2).ok :=
  Job.join _ 3 check_lllrlrlrrllrrlrl check_lllrlrlrrllrrlrr

theorem check_lllrlrlrrllrrl : (((((((((((((((curveJob true).l 0).l 2).l 1).r 2).l 0).r 1).l 4).r 0).r 1).l 2).l 3).r 3).r 1).l 4).ok :=
  Job.join _ 2 check_lllrlrlrrllrrll check_lllrlrlrrllrrlr

theorem check_lllrlrlrrllrrrlll : ((((((((((((((((((curveJob true).l 0).l 2).l 1).r 2).l 0).r 1).l 4).r 0).r 1).l 2).l 3).r 3).r 1).r 4).l 0).l 0).l 1).ok := by
  apply Job.checked _ 13 0x7384e73848239c27384e738480100e739c0011ce7080a339ce121ce139ce12080221ce039ce011ce0090a508ce709ce70900739ce0110e73844139c0739c0411ce70882029425284832080739ce1010e738007384e139ce111ce40808239c07380e1214a119ce139ce1200e7384473882739c222948301040090a50148339c2739c24021080904739c0139c0739c0121ce7004440210840404421002050239c2739c2101ce7080e5014442940510887384e73840239ce1014e12888828ca311028414042942500c4341d010210809108221000808839c2040908404081102811ce7004e73802039c27384a301ce0414e101464104e501ca02882521447380a0288e50144129422090a828ca00886021ce239c20294802944529422090a50944511062
  decide +kernel

theorem check_lllrlrlrrllrrrllr : ((((((((((((((((((curveJob true).l 0).l 2).l 1).r 2).l 0).r 1).l 4).r 0).r 1).l 2).l 3).r 3).r 1).r 4).l 0).l 0).r 1).ok := by
  apply Job.checked _ 13 0x7380e73844139c0739c02080e73804739ce1100e73802739ce00900221ce7088e73840519ce7088e709ce70904011027384e7080e709ce0104e73848739c0111ce709ce0090e73802201ce7090e7384473882039ce021ce73844409ce039c07384e708824008242948529085290a420c0439ce03808739c0101ce039c0828c8439c07384e828c80414622210520c4139ce009ce039c0741464084e70a0a3214602210128c40208a52148528883
  decide +kernel

theorem check_lllrlrlrrllrrrll : (((((((((((((((((curveJob true).l 0).l 2).l 1).r 2).l 0).r 1).l 4).r 0).r 1).l 2).l 3).r 3).r 1).r 4).l 0).l 0).ok :=
  Job.join _ 1 check_lllrlrlrrllrrrlll check_lllrlrlrrllrrrllr

theorem check_lllrlrlrrllrrrlr : (((((((((((((((((curveJob true).l 0).l 2).l 1).r 2).l 0).r 1).l 4).r 0).r 1).l 2).l 3).r 3).r 1).r 4).l 0).r 0).ok := by
  apply Job.checked _ 12 0x739c2239ce111ce039ce01040239ce70808739c0139ce021ce7380240804519ce039ce0080e709ce039c21021052146328c44420284148301462110e709ce101ce041ce1188e739c0411ce73808208047384e73848239c2739ce001047384e739c0020820420284202021ce7010e73808139ce121ce73802409ce14202519040420284050519002194a029401290a218881
  decide +kernel

theorem check_lllrlrlrrllrrrl : ((((((((((((((((curveJob true).l 0).l 2).l 1).r 2).l 0).r 1).l 4).r 0).r 1).l 2).l 3).r 3).r 1).r 4).l 0).ok :=
  Job.join _ 0 check_lllrlrlrrllrrrll check_lllrlrlrrllrrrlr

theorem check_lllrlrlrrllrrrr : ((((((((((((((((curveJob true).l 0).l 2).l 1).r 2).l 0).r 1).l 4).r 0).r 1).l 2).l 3).r 3).r 1).r 4).r 0).ok := by
  apply Job.checked _ 8 0x1ce73844439ce70104139ce70804739c0139ce1020a31088739ce1008e73840739ce1201080146211020
  decide +kernel

theorem check_lllrlrlrrllrrr : (((((((((((((((curveJob true).l 0).l 2).l 1).r 2).l 0).r 1).l 4).r 0).r 1).l 2).l 3).r 3).r 1).r 4).ok :=
  Job.join _ 0 check_lllrlrlrrllrrrl check_lllrlrlrrllrrrr

theorem check_lllrlrlrrllrr : ((((((((((((((curveJob true).l 0).l 2).l 1).r 2).l 0).r 1).l 4).r 0).r 1).l 2).l 3).r 3).r 1).ok :=
  Job.join _ 4 check_lllrlrlrrllrrl check_lllrlrlrrllrrr

theorem check_lllrlrlrrllr : (((((((((((((curveJob true).l 0).l 2).l 1).r 2).l 0).r 1).l 4).r 0).r 1).l 2).l 3).r 3).ok :=
  Job.join _ 1 check_lllrlrlrrllrl check_lllrlrlrrllrr

theorem check_lllrlrlrrll : ((((((((((((curveJob true).l 0).l 2).l 1).r 2).l 0).r 1).l 4).r 0).r 1).l 2).l 3).ok :=
  Job.join _ 3 check_lllrlrlrrlll check_lllrlrlrrllr

theorem check_lllrlrlrrlrlll : (((((((((((((((curveJob true).l 0).l 2).l 1).r 2).l 0).r 1).l 4).r 0).r 1).l 2).r 3).l 3).l 0).l 1).ok := by
  apply Job.checked _ 9 0x7401024202741101020443a008400884004141ce040887390e82080739c04420820a1004200411ce04090702044420820810840008121004088840048401080110209d004110820508208e81210021d040a1041010802082420080a1002210010404
  decide +kernel

theorem check_lllrlrlrrlrllrllll : (((((((((((((((((((curveJob true).l 0).l 2).l 1).r 2).l 0).r 1).l 4).r 0).r 1).l 2).r 3).l 3).l 0).r 1).l 4).l 0).l 3).l 1).ok := by
  apply Job.checked _ 9 0x1ce139c2039c0811108008e701d002204139c8741047390e8208084010211ce041c04408204210102100221040a10111ce0385073840442008209080090822104020410110802082
  decide +kernel

theorem check_lllrlrlrrlrllrlllr : (((((((((((((((((((curveJob true).l 0).l 2).l 1).r 2).l 0).r 1).l 4).r 0).r 1).l 2).r 3).l 3).l 0).r 1).l 4).l 0).l 3).r 1).ok := by
  apply Job.checked _ 14 0x8400e7380273a04239ce200487380e73840439ce0005070a0874110242081008834210102100208e73808841047390e7204e8221002080840504105082210401ce139ce13804439ce70104139c0709ce139c270104039c27380873850239c0811047390e72204209ce139c0239c07384e0110e701ce03a0441040442007385040210142020208e701ce70088739c0209ce139c28208e73904739c2408088420204200410460420080a1004040739c04408e81204139ce021ce439c810210411ce139c804082042028221044200101ce039c0139c273840039c0738005400a508c4439c0738087380e70100142101020283810139ce008005400a508c8218105400a510ca41a108080a5094a1094430150029443110e822047380e140808411080202810087391023a0413a04740807408204202828ca5080a21900142008221000a100411080a080008644200840482
  decide +kernel

theorem check_lllrlrlrrlrllrlll : ((((((((((((((((((curveJob true).l 0).l 2).l 1).r 2).l 0).r 1).l 4).r 0).r 1).l 2).r 3).l 3).l 0).r 1).l 4).l 0).l 3).ok :=
  Job.join _ 1 check_lllrlrlrrlrllrllll check_lllrlrlrrlrllrlllr

theorem check_lllrlrlrrlrllrllr : ((((((((((((((((((curveJob true).l 0).l 2).l 1).r 2).l 0).r 1).l 4).r 0).r 1).l 2).r 3).l 3).l 0).r 1).l 4).l 0).r 3).ok := by
  apply Job.checked _ 3 0x84050442081
  decide +kernel

theorem check_lllrlrlrrlrllrll : (((((((((((((((((curveJob true).l 0).l 2).l 1).r 2).l 0).r 1).l 4).r 0).r 1).l 2).r 3).l 3).l 0).r 1).l 4).l 0).ok :=
  Job.join _ 3 check_lllrlrlrrlrllrlll check_lllrlrlrrlrllrllr

theorem check_lllrlrlrrlrllrlr : (((((((((((((((((curveJob true).l 0).l 2).l 1).r 2).l 0).r 1).l 4).r 0).r 1).l 2).r 3).l 3).l 0).r 1).l 4).r 0).ok := by
  apply Job.checked _ 11 0x84050840427381023a0014088739ce0211084108239ce101ce040881420884042201d004110820508208e72210421d04420040a10412104420882002042028208833a0880a1042210411ce4420844200820908208e82204841081005080a04840482
  decide +kernel

theorem check_lllrlrlrrlrllrl : ((((((((((((((((curveJob true).l 0).l 2).l 1).r 2).l 0).r 1).l 4).r 0).r 1).l 2).r 3).l 3).l 0).r 1).l 4).ok :=
  Job.join _ 0 check_lllrlrlrrlrllrll check_lllrlrlrrlrllrlr

theorem check_lllrlrlrrlrllrr : ((((((((((((((((curveJob true).l 0).l 2).l 1).r 2).l 0).r 1).l 4).r 0).r 1).l 2).r 3).l 3).l 0).r 1).r 4).ok := by
  apply Job.checked _ 12 0x74050239ce70808840448110e802048404e7384884044042002204e809ce7084081210139ce021ce7090284202411ce039c2811ce738024010e7384e709c202210840404104084202010c884110809ce139c010210011d0039c28110e738088104e7384e021ce40a10801108004404200220c20
  decide +kernel

theorem check_lllrlrlrrlrllr : (((((((((((((((curveJob true).l 0).l 2).l 1).r 2).l 0).r 1).l 4).r 0).r 1).l 2).r 3).l 3).l 0).r 1).ok :=
  Job.join _ 4 check_lllrlrlrrlrllrl check_lllrlrlrrlrllrr

theorem check_lllrlrlrrlrll : ((((((((((((((curveJob true).l 0).l 2).l 1).r 2).l 0).r 1).l 4).r 0).r 1).l 2).r 3).l 3).l 0).ok :=
  Job.join _ 1 check_lllrlrlrrlrlll check_lllrlrlrrlrllr

theorem check_lllrlrlrrlrlr : ((((((((((((((curveJob true).l 0).l 2).l 1).r 2).l 0).r 1).l 4).r 0).r 1).l 2).r 3).l 3).r 0).ok := by
  apply Job.checked _ 10 0x1ce1409080a101420281008042104220e80102840508404044210102100404881110741008121080010220408420204202411108021010a0e802044421022040841102420814210102100220484110208081
  decide +kernel

theorem check_lllrlrlrrlrl : (((((((((((((curveJob true).l 0).l 2).l 1).r 2).l 0).r 1).l 4).r 0).r 1).l 2).r 3).l 3).ok :=
  Job.join _ 0 check_lllrlrlrrlrll check_lllrlrlrrlrlr

theorem check_lllrlrlrrlrr : (((((((((((((curveJob true).l 0).l 2).l 1).r 2).l 0).r 1).l 4).r 0).r 1).l 2).r 3).r 3).ok := by
  apply Job.checked _ 5 0x14a5200a5004a8220a14000528024
  decide +kernel

theorem check_lllrlrlrrlr : ((((((((((((curveJob true).l 0).l 2).l 1).r 2).l 0).r 1).l 4).r 0).r 1).l 2).r 3).ok :=
  Job.join _ 3 check_lllrlrlrrlrl check_lllrlrlrrlrr

theorem check_lllrlrlrrl : (((((((((((curveJob true).l 0).l 2).l 1).r 2).l 0).r 1).l 4).r 0).r 1).l 2).ok :=
  Job.join _ 3 check_lllrlrlrrll check_lllrlrlrrlr

theorem check_lllrlrlrrrll : (((((((((((((curveJob true).l 0).l 2).l 1).r 2).l 0).r 1).l 4).r 0).r 1).r 2).l 4).l 3).ok := by
  apply Job.checked _ 17 0x5290a5214a4214a4214e739c2039c27384e1014a4000a300825294852908539c0039ce708007384e701c2029420014600946221ce709ce70880039ce411ce039ce02146201ce039ce001462094e7384022948029ce139c20114a1010a7380a3114e7008a50808129403000222948529485290a5210a52148429c0739c00294850000109462294a5214e02940500021294a21104429c07380e1394e021ce408005280a5004a5090e73808739c20294052808401ce439c0738080088a50940528485290a520485284a02942429485290240800529061110a3394e221ce4094a439ce121ce7010e72040229487384e73848010405280a029405010e701c2739c0239c4101ce7008e7104e73904519ce72082021ce7008a73804039c47390012942329ce028c4539c02094e701c222942021464008a501405280a021ce139c07080e701c27380e128c0439c4738027384a301ce7010a5200e701c0128c80104a501483004a3
  decide +kernel

theorem check_lllrlrlrrrlrll : (((((((((((((((curveJob true).l 0).l 2).l 1).r 2).l 0).r 1).l 4).r 0).r 1).r 2).l 4).r 3).l 3).l 1).ok := by
  apply Job.checked _ 9 0x1ce7010e7004e701ce039c273840411ce701ce02082039c073808739c0439c8139c073908739c8208047380e701ce139c2020827380e701c2439c8739c0411ce701027390e73808239ce02040239c07384e039c073802410400
  decide +kernel

end StatePeaks.Proof.PlanarProof.FarRangeTree
