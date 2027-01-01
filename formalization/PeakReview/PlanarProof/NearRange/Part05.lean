module

public import PeakReview.PlanarProof.CurveCheck

/-!
NearRange enclosure, leaves 23386 through 28032 of 45992.
Each natural literal stores five-bit instructions in preorder, low bits first.
A branch consumes both children. Each terminal requires its exact leaf check.
-/

@[expose] public section

namespace StatePeaks.Proof.PlanarProof.NearRangeTree
open StatePeaks.Proof.CorrectionProof

set_option maxHeartbeats 12000000
set_option maxRecDepth 16384

theorem check_llllllrrrllrllrrlllrlrrllrrllrrrlrrllrrrr : ((((((((((((((((((((((((((((((((((((((((((curveJob false).l 0).l 2).l 1).l 2).l 0).l 1).r 0).r 1).r 3).l 1).l 3).r 4).l 0).l 3).r 4).r 1).l 0).l 1).l 3).r 2).l 2).r 4).r 0).l 2).l 1).r 4).r 0).l 2).l 1).r 4).r 0).r 1).l 0).r 4).r 3).l 3).l 3).r 1).r 0).r 4).r 1).ok := by
  apply Job.checked _ 16 0x8318c0218c60102631804318c0204c631086300c621026318203188631024080084200442008200c6018c608086300c630404098c43188131806218c0310203188631026300c43180620401008824a524008a842028404863180431886310203188631026310c620406310c6204c6218c4084003182630426304c608406304c6084c6098c10800431806218c031026300c43180620426310c6204c6218c408406300c431806204c6098c1080803180630086300c601026304c6218c4080c6018c0090c6098c431881018c0318012040630066310c6204c6218c4080c6098c4098c13188100086300c4318863100131886300c4080c6218c4098c431881018c1310c601880004c63002331806218c031026304c620404004424a42948402421013182630406304c608006300c600486310c031886004c6018c009006304c6080c6098c1000c6018c0090c621806310c0098c03180120022125214a42011060
  decide +kernel

theorem check_llllllrrrllrllrrlllrlrrllrrllrrrlrrlr : ((((((((((((((((((((((((((((((((((((((curveJob false).l 0).l 2).l 1).l 2).l 0).l 1).r 0).r 1).r 3).l 1).l 3).r 4).l 0).l 3).r 4).r 1).l 0).l 1).l 3).r 2).l 2).r 4).r 0).l 2).l 1).r 4).r 0).l 2).l 1).r 4).r 0).r 1).l 0).r 4).r 3).l 3).r 3).ok := by
  apply Job.checked _ 0 0x5
  decide +kernel

theorem check_llllllrrrllrllrrlllrlrrllrrllrrrlrrr : (((((((((((((((((((((((((((((((((((((curveJob false).l 0).l 2).l 1).l 2).l 0).l 1).r 0).r 1).r 3).l 1).l 3).r 4).l 0).l 3).r 4).r 1).l 0).l 1).l 3).r 2).l 2).r 4).r 0).l 2).l 1).r 4).r 0).l 2).l 1).r 4).r 0).r 1).l 0).r 4).r 3).r 3).ok := by
  apply Job.checked _ 0 0x5
  decide +kernel

theorem check_llllllrrrllrllrrlllrlrrllrrllrrrrl : (((((((((((((((((((((((((((((((((((curveJob false).l 0).l 2).l 1).l 2).l 0).l 1).r 0).r 1).r 3).l 1).l 3).r 4).l 0).l 3).r 4).r 1).l 0).l 1).l 3).r 2).l 2).r 4).r 0).l 2).l 1).r 4).r 0).l 2).l 1).r 4).r 0).r 1).r 0).l 4).ok := by
  apply Job.checked _ 12 0x5298c131886310203180630406304c6084c6098c10800431886310c620406310c6204c6218c40800631804318863102031826218c131006310c60188100026300c6010c6018803180630086300c400480194c6098c431881018c1318243182630426310c620400218c6010c6218c4080c609886304c4018c1310c609880000c630086310c620406304c6080c6098c1000c6098c0010013180630086304c609006300c6010c6018c02002400c233182631006300c43180620403
  decide +kernel

theorem check_llllllrrrllrllrrlllrlrrllrrllrrrrr : (((((((((((((((((((((((((((((((((((curveJob false).l 0).l 2).l 1).l 2).l 0).l 1).r 0).r 1).r 3).l 1).l 3).r 4).l 0).l 3).r 4).r 1).l 0).l 1).l 3).r 2).l 2).r 4).r 0).l 2).l 1).r 4).r 0).l 2).l 1).r 4).r 0).r 1).r 0).r 4).ok := by
  apply Job.checked _ 15 0x14c630406304c6098c1200863182031826310c620404094c6218c60802631804318c0204c63008631804098c6010c63008108006304c6084c6300863180408108098c13182631801200c6098c1218c4318062040431826304c6018c009006304c6090c601886300c4080811252920440218c6010c630081318c0218c6010c631081018c63040031806310c620404080c6098c1098c6010c630081018c6010c630081318c4018c031086318803180621020318c0218c6010263180431806210c630086300c4204010102300cc6218c4318c0010c6218c43188100403
  decide +kernel

theorem check_llllllrrrllrllrrlllrlrrllrrllrrrr : ((((((((((((((((((((((((((((((((((curveJob false).l 0).l 2).l 1).l 2).l 0).l 1).r 0).r 1).r 3).l 1).l 3).r 4).l 0).l 3).r 4).r 1).l 0).l 1).l 3).r 2).l 2).r 4).r 0).l 2).l 1).r 4).r 0).l 2).l 1).r 4).r 0).r 1).r 0).ok :=
  Job.join _ 4 check_llllllrrrllrllrrlllrlrrllrrllrrrrl check_llllllrrrllrllrrlllrlrrllrrllrrrrr

theorem check_llllllrrrllrllrrlllrlrrllrrlrl : (((((((((((((((((((((((((((((((curveJob false).l 0).l 2).l 1).l 2).l 0).l 1).r 0).r 1).r 3).l 1).l 3).r 4).l 0).l 3).r 4).r 1).l 0).l 1).l 3).r 2).l 2).r 4).r 0).l 2).l 1).r 4).r 0).l 2).r 1).l 4).ok := by
  apply Job.checked _ 13 0x531806218c031026300c43180620406304c6080c6098c1000c6018c009006300c431806204c601886300c4080c6098c1018c131820018c0318012002331826304033182630426304c608406300c43180620404294c621806310c0098c031801218c03180131824018c4300c621801318063002431806300263008008c66300c601066300c431806204c6098c108080298c0310c60188131806218c03102031806218c031026304c4318262000031806218c031026300c43180620406300c431806204c609886304c400001198c131820198c131881318263042031806218c031020214a6310c031886004c6018c0090c6018c0098c0200c621806310c0098c031801218c031801318040046331806300c408cc601886300c4098c13182101001420284042840486304c431826200c601886300c4004c621806310c0090c621806310c0098c031801200c60188631006300c431880098c4300c621801218c4300c621801318064002400440
  decide +kernel

theorem check_llllllrrrllrllrrlllrlrrllrrlrrlll : ((((((((((((((((((((((((((((((((((curveJob false).l 0).l 2).l 1).l 2).l 0).l 1).r 0).r 1).r 3).l 1).l 3).r 4).l 0).l 3).r 4).r 1).l 0).l 1).l 3).r 2).l 2).r 4).r 0).l 2).l 1).r 4).r 0).l 2).r 1).r 4).l 0).l 1).l 0).ok := by
  apply Job.checked _ 8 0x8411013188631006310c620026300c600486300c43180620406310c6000c6218c0004c6018c0090c601886300c4080223188631026310c620426300c43180620404
  decide +kernel

theorem check_llllllrrrllrllrrlllrlrrllrrlrrllr : ((((((((((((((((((((((((((((((((((curveJob false).l 0).l 2).l 1).l 2).l 0).l 1).r 0).r 1).r 3).l 1).l 3).r 4).l 0).l 3).r 4).r 1).l 0).l 1).l 3).r 2).l 2).r 4).r 0).l 2).l 1).r 4).r 0).l 2).r 1).r 4).l 0).l 1).r 0).ok := by
  apply Job.checked _ 17 0x52a1012a1013182630426304c60800840406304c8000c802081420200990040508091080a08120868411010210140504411080a0882050822088405040a0010a10141108205080a08120863420280a083294a94852908129025240812601886300c408129225240a5244a40620406300c6004c60900118c66300c6204c6018c408066310c6204c6218c4084c601886300c408089118c43188131806218c03100131806218c0310203182630426304c608004014a54a4062252031029480c43180620406300c6004c6018c009006310c44a4062188131806218c03102031806310c0098c0318012002318cc6218c4098c431806204033188631026304c43180620026300c431806204044a48231826218c131026300c43180620406300c43180620406304c6084c6098c100080089080a02840486304c6084c6098c1000c6018c0090c6018c0098c1200c6098c1098c131820018c031801218c0318013182400444
  decide +kernel

theorem check_llllllrrrllrllrrlllrlrrllrrlrrll : (((((((((((((((((((((((((((((((((curveJob false).l 0).l 2).l 1).l 2).l 0).l 1).r 0).r 1).r 3).l 1).l 3).r 4).l 0).l 3).r 4).r 1).l 0).l 1).l 3).r 2).l 2).r 4).r 0).l 2).l 1).r 4).r 0).l 2).r 1).r 4).l 0).l 1).ok :=
  Job.join _ 0 check_llllllrrrllrllrrlllrlrrllrrlrrlll check_llllllrrrllrllrrlllrlrrllrrlrrllr

theorem check_llllllrrrllrllrrlllrlrrllrrlrrlr : (((((((((((((((((((((((((((((((((curveJob false).l 0).l 2).l 1).l 2).l 0).l 1).r 0).r 1).r 3).l 1).l 3).r 4).l 0).l 3).r 4).r 1).l 0).l 1).l 3).r 2).l 2).r 4).r 0).l 2).l 1).r 4).r 0).l 2).r 1).r 4).l 0).r 1).ok := by
  apply Job.checked _ 15 0x14a5318263040631801018c031801218c03180131824018c13182031826304003180630024318063002630480098c13180431806200c6098c1218c131001218c431881318863102131806218c0310203182630426304c60800400ca6310c6200c6218c4004c6018c0090c6018c0098c1200c6218c4018c431880098c031801218c03180131824004c6098c0218c031006304c6010c601880090c6218c4098c431881098c0310c601881018c13182131826304002006118d080a088225213182031806300c4080c601886300c4018c0310c6098c1000013182631801018c0310c601880090c608c4818cc6098c1098c131820018c031801218c13182031824018c1310c60988131806218c03102031806218c031020091080202840486304c6084c6098c1000c6018c0090c6018c0098c1200c6098c1098c131820018c031801218c0310c60188100446310c6204c6218c4084c601886300c408080
  decide +kernel

theorem check_llllllrrrllrllrrlllrlrrllrrlrrl : ((((((((((((((((((((((((((((((((curveJob false).l 0).l 2).l 1).l 2).l 0).l 1).r 0).r 1).r 3).l 1).l 3).r 4).l 0).l 3).r 4).r 1).l 0).l 1).l 3).r 2).l 2).r 4).r 0).l 2).l 1).r 4).r 0).l 2).r 1).r 4).l 0).ok :=
  Job.join _ 1 check_llllllrrrllrllrrlllrlrrllrrlrrll check_llllllrrrllrllrrlllrlrrllrrlrrlr

theorem check_llllllrrrllrllrrlllrlrrllrrlrrrlll : (((((((((((((((((((((((((((((((((((curveJob false).l 0).l 2).l 1).l 2).l 0).l 1).r 0).r 1).r 3).l 1).l 3).r 4).l 0).l 3).r 4).r 1).l 0).l 1).l 3).r 2).l 2).r 4).r 0).l 2).l 1).r 4).r 0).l 2).r 1).r 4).r 0).l 1).l 0).l 4).ok := by
  apply Job.checked _ 11 0x14a6310c6204c6218c4080c6018c0098c1200c6218c4098c431881018c13182031824004c601886300c4018c0310c601880090c6098c0218c031006304c6010c601880098c4318803188631001200c6218c4098c431881018c03180131824018c1318203180630024318063002630480098c0310c60188031806218c031001218c431881318863102131806218c0310203182630426304c6080040046331806218c031026300c43180620403
  decide +kernel

theorem check_llllllrrrllrllrrlllrlrrllrrlrrrllrl : ((((((((((((((((((((((((((((((((((((curveJob false).l 0).l 2).l 1).l 2).l 0).l 1).r 0).r 1).r 3).l 1).l 3).r 4).l 0).l 3).r 4).r 1).l 0).l 1).l 3).r 2).l 2).r 4).r 0).l 2).l 1).r 4).r 0).l 2).r 1).r 4).r 0).l 1).l 0).r 4).l 3).ok := by
  apply Job.checked _ 9 0x20c0318204202042028210c60200840486301004102142088410244a5210252900529018c408009481290a52100129218c4098c431881000294a42031806300804a42930406300c601001208c600d03
  decide +kernel

theorem check_llllllrrrllrllrrlllrlrrllrrlrrrllrrllll : ((((((((((((((((((((((((((((((((((((((((curveJob false).l 0).l 2).l 1).l 2).l 0).l 1).r 0).r 1).r 3).l 1).l 3).r 4).l 0).l 3).r 4).r 1).l 0).l 1).l 3).r 2).l 2).r 4).r 0).l 2).l 1).r 4).r 0).l 2).r 1).r 4).r 0).l 1).l 0).r 4).r 3).l 3).l 3).l 1).l 0).ok := by
  apply Job.checked _ 15 0x5421013182631026304c608006300c600486300c6004c630024018c431806204c6098c1000c6018c0090c6018c430026300c600480088494852908046310c6204c60188031826218c031006300c400486304c431806200c60188031826218c031006304c4004c6218c4018c43188009005418c0310c601881318063042031806310c0090c621806310c0098c031801200424a4022a0c601886300c4098c131821018c4300c621801218c4300c6218013180630024008494804131826218c031006300c4018c1310c601880318062002431826218c031006304c4018c031801318043180630080098c431880318863100120026310c6200c6218c4004c6018c0090c6018c0098c1200c6218c4018c431880098c031801218c0318013182400483
  decide +kernel

theorem check_llllllrrrllrllrrlllrlrrllrrlrrrllrrlllrl : (((((((((((((((((((((((((((((((((((((((((curveJob false).l 0).l 2).l 1).l 2).l 0).l 1).r 0).r 1).r 3).l 1).l 3).r 4).l 0).l 3).r 4).r 1).l 0).l 1).l 3).r 2).l 2).r 4).r 0).l 2).l 1).r 4).r 0).l 2).r 1).r 4).r 0).l 1).l 0).r 4).r 3).l 3).l 3).l 1).r 0).l 4).ok := by
  apply Job.checked _ 10 0x18c4310c62188131886218c43102031886218c431026310c431886204003188631026310c620406300c43180620406304c6080c6098c100080418c43188131806218c0310203188631026300c431806200203180631026300c60840412524118c4310c62188031886218c0310c4084c60188630086300c43180408001
  decide +kernel

theorem check_llllllrrrllrllrrlllrlrrllrrlrrrllrrlllrrl : ((((((((((((((((((((((((((((((((((((((((((curveJob false).l 0).l 2).l 1).l 2).l 0).l 1).r 0).r 1).r 3).l 1).l 3).r 4).l 0).l 3).r 4).r 1).l 0).l 1).l 3).r 2).l 2).r 4).r 0).l 2).l 1).r 4).r 0).l 2).r 1).r 4).r 0).l 1).l 0).r 4).r 3).l 3).l 3).l 1).r 0).r 4).l 1).ok := by
  apply Job.checked _ 14 0x20c6098c60808631804318c0218c601020318c0218c6010c63008100406300c6304043180631820204c6218c4098c0310c601881018c43188131806218c031020080824a4822a1080a1010a101218c13188631020318c0218c601026310c6204c6218c40840031806218c031026300c4318062040431826218c131026300c43180620406310c6080c6218c408406300c431806204c6098c100080318c0218c601026310c6204c6218c4080c6218c4098c43188108006300c4318263040131806218c031020218c0310c60188131806218c0310213188631026310c62042031806218c031026304c60840400448404c6098c1018c131820018c031801218c0318013180630024018c1318203182630400318063002431886018c430026300c600480088824a4894a40008860
  decide +kernel

theorem check_llllllrrrllrllrrlllrlrrllrrlrrrllrrlllrrr : ((((((((((((((((((((((((((((((((((((((((((curveJob false).l 0).l 2).l 1).l 2).l 0).l 1).r 0).r 1).r 3).l 1).l 3).r 4).l 0).l 3).r 4).r 1).l 0).l 1).l 3).r 2).l 2).r 4).r 0).l 2).l 1).r 4).r 0).l 2).r 1).r 4).r 0).l 1).l 0).r 4).r 3).l 3).l 3).l 1).r 0).r 4).r 1).ok := by
  apply Job.checked _ 15 0x210431826304863182031826304c609004318c0218c6010c63008100406300c6004c63002631820090c6098c431881018c031801218c43188131806218c031020080824a482415080200822104410284050441026304c6304043188631026300c4318062040031806218c031026300c43180620404318833188631026300c43180620026300c43180620406304c6084c6098c10008031826304c620406310c609880318c1018c120406300c431806204c601886300c40808631066304c431826204c601886300c4080c601886300c4080c6218c4098c1318200100110d080a086300c431806204c609886304c4000c601886300c4080c601886300c4098c0310c601881018c0310c6218c400401110494812901040
  decide +kernel

theorem check_llllllrrrllrllrrlllrlrrllrrlrrrllrrlllrr : (((((((((((((((((((((((((((((((((((((((((curveJob false).l 0).l 2).l 1).l 2).l 0).l 1).r 0).r 1).r 3).l 1).l 3).r 4).l 0).l 3).r 4).r 1).l 0).l 1).l 3).r 2).l 2).r 4).r 0).l 2).l 1).r 4).r 0).l 2).r 1).r 4).r 0).l 1).l 0).r 4).r 3).l 3).l 3).l 1).r 0).r 4).ok :=
  Job.join _ 1 check_llllllrrrllrllrrlllrlrrllrrlrrrllrrlllrrl check_llllllrrrllrllrrlllrlrrllrrlrrrllrrlllrrr

theorem check_llllllrrrllrllrrlllrlrrllrrlrrrllrrlllr : ((((((((((((((((((((((((((((((((((((((((curveJob false).l 0).l 2).l 1).l 2).l 0).l 1).r 0).r 1).r 3).l 1).l 3).r 4).l 0).l 3).r 4).r 1).l 0).l 1).l 3).r 2).l 2).r 4).r 0).l 2).l 1).r 4).r 0).l 2).r 1).r 4).r 0).l 1).l 0).r 4).r 3).l 3).l 3).l 1).r 0).ok :=
  Job.join _ 4 check_llllllrrrllrllrrlllrlrrllrrlrrrllrrlllrl check_llllllrrrllrllrrlllrlrrllrrlrrrllrrlllrr

theorem check_llllllrrrllrllrrlllrlrrllrrlrrrllrrlll : (((((((((((((((((((((((((((((((((((((((curveJob false).l 0).l 2).l 1).l 2).l 0).l 1).r 0).r 1).r 3).l 1).l 3).r 4).l 0).l 3).r 4).r 1).l 0).l 1).l 3).r 2).l 2).r 4).r 0).l 2).l 1).r 4).r 0).l 2).r 1).r 4).r 0).l 1).l 0).r 4).r 3).l 3).l 3).l 1).ok :=
  Job.join _ 0 check_llllllrrrllrllrrlllrlrrllrrlrrrllrrllll check_llllllrrrllrllrrlllrlrrllrrlrrrllrrlllr

theorem check_llllllrrrllrllrrlllrlrrllrrlrrrllrrllrl : ((((((((((((((((((((((((((((((((((((((((curveJob false).l 0).l 2).l 1).l 2).l 0).l 1).r 0).r 1).r 3).l 1).l 3).r 4).l 0).l 3).r 4).r 1).l 0).l 1).l 3).r 2).l 2).r 4).r 0).l 2).l 1).r 4).r 0).l 2).r 1).r 4).r 0).l 1).l 0).r 4).r 3).l 3).l 3).r 1).l 0).ok := by
  apply Job.checked _ 14 0x150840504318263040631801018c031801218c03180131824018c03182131826304003180630024318063002630480088c6218c4098c431881098c0310c601881010494812901046310c6204c6218c4084c601886300c4080c6218c4018c431880090032a108098c131821318263040031806300243180630026304803182630426304c608006300c600486300c6004c60900110929008c6218c4098c431881098c0310c601881010c6218c4098c031006310c6204c601880098c43188031886310012006131826218c131026300c43180620406300c43180620406304c431826204c601886300c4080c601886300c408024
  decide +kernel

theorem check_llllllrrrllrllrrlllrlrrllrrlrrrllrrllrrl : (((((((((((((((((((((((((((((((((((((((((curveJob false).l 0).l 2).l 1).l 2).l 0).l 1).r 0).r 1).r 3).l 1).l 3).r 4).l 0).l 3).r 4).r 1).l 0).l 1).l 3).r 2).l 2).r 4).r 0).l 2).l 1).r 4).r 0).l 2).r 1).r 4).r 0).l 1).l 0).r 4).r 3).l 3).l 3).r 1).r 0).l 4).ok := by
  apply Job.checked _ 7 0x18c1310c60988131826218c13102031826218c131026304c4318262040031826218c131026304c43182620406300c43180431806218c02040031886218c431026304c43188620406304c431886204c609886310c408006304c431826204c609886304c4080c60188630086300c43180408001
  decide +kernel

theorem check_llllllrrrllrllrrlllrlrrllrrlrrrllrrllrrrl : ((((((((((((((((((((((((((((((((((((((((((curveJob false).l 0).l 2).l 1).l 2).l 0).l 1).r 0).r 1).r 3).l 1).l 3).r 4).l 0).l 3).r 4).r 1).l 0).l 1).l 3).r 2).l 2).r 4).r 0).l 2).l 1).r 4).r 0).l 2).r 1).r 4).r 0).l 1).l 0).r 4).r 3).l 3).l 3).r 1).r 0).r 4).l 1).ok := by
  apply Job.checked _ 16 0x8410c6098c1218c6080c6304c609004318c1018c1318263048020406300c6004c6018c0090c6098c620406300c600486304c6218c4080c6018c00902022108081004202840424420282110840008021012210140081298c43188431889480c4204c6218c03100631086310c60188031806210203188631026310c620426300c43180620406304c6084c6098c100080194c6098c1218c6080c6010c63040630081024c0310c60188031806218c03100122524118c4198c431881318863102131806218c0310203182630426304c60800400c22420080a101218c431881318863102031806218c03102031826218c131006304c43182620006300c43180620401110024a52900002
  decide +kernel

theorem check_llllllrrrllrllrrlllrlrrllrrlrrrllrrllrrrr : ((((((((((((((((((((((((((((((((((((((((((curveJob false).l 0).l 2).l 1).l 2).l 0).l 1).r 0).r 1).r 3).l 1).l 3).r 4).l 0).l 3).r 4).r 1).l 0).l 1).l 3).r 2).l 2).r 4).r 0).l 2).l 1).r 4).r 0).l 2).r 1).r 4).r 0).l 1).l 0).r 4).r 3).l 3).l 3).r 1).r 0).r 4).r 1).ok := by
  apply Job.checked _ 13 0x2104318263048631820318c1004c631820018c63008009006300c6004c6018c0090c6098c1018c031801218c131820318063002408086310c6204c6218c4018c431881080c6218c4018c431880090c60188630086300c431804098c4310c60188620400298c431884318863108131886300c4018c4218c431806200c62102031886218c131006310c43188620426300c43180431806218c020400185082202840428404893012600526024c0090c6018c0098c1200c6218c4098c431881018c0310c601881004440092949002
  decide +kernel

theorem check_llllllrrrllrllrrlllrlrrllrrlrrrllrrllrrr : (((((((((((((((((((((((((((((((((((((((((curveJob false).l 0).l 2).l 1).l 2).l 0).l 1).r 0).r 1).r 3).l 1).l 3).r 4).l 0).l 3).r 4).r 1).l 0).l 1).l 3).r 2).l 2).r 4).r 0).l 2).l 1).r 4).r 0).l 2).r 1).r 4).r 0).l 1).l 0).r 4).r 3).l 3).l 3).r 1).r 0).r 4).ok :=
  Job.join _ 1 check_llllllrrrllrllrrlllrlrrllrrlrrrllrrllrrrl check_llllllrrrllrllrrlllrlrrllrrlrrrllrrllrrrr

theorem check_llllllrrrllrllrrlllrlrrllrrlrrrllrrllrr : ((((((((((((((((((((((((((((((((((((((((curveJob false).l 0).l 2).l 1).l 2).l 0).l 1).r 0).r 1).r 3).l 1).l 3).r 4).l 0).l 3).r 4).r 1).l 0).l 1).l 3).r 2).l 2).r 4).r 0).l 2).l 1).r 4).r 0).l 2).r 1).r 4).r 0).l 1).l 0).r 4).r 3).l 3).l 3).r 1).r 0).ok :=
  Job.join _ 4 check_llllllrrrllrllrrlllrlrrllrrlrrrllrrllrrl check_llllllrrrllrllrrlllrlrrllrrlrrrllrrllrrr

theorem check_llllllrrrllrllrrlllrlrrllrrlrrrllrrllr : (((((((((((((((((((((((((((((((((((((((curveJob false).l 0).l 2).l 1).l 2).l 0).l 1).r 0).r 1).r 3).l 1).l 3).r 4).l 0).l 3).r 4).r 1).l 0).l 1).l 3).r 2).l 2).r 4).r 0).l 2).l 1).r 4).r 0).l 2).r 1).r 4).r 0).l 1).l 0).r 4).r 3).l 3).l 3).r 1).ok :=
  Job.join _ 0 check_llllllrrrllrllrrlllrlrrllrrlrrrllrrllrl check_llllllrrrllrllrrlllrlrrllrrlrrrllrrllrr

theorem check_llllllrrrllrllrrlllrlrrllrrlrrrllrrll : ((((((((((((((((((((((((((((((((((((((curveJob false).l 0).l 2).l 1).l 2).l 0).l 1).r 0).r 1).r 3).l 1).l 3).r 4).l 0).l 3).r 4).r 1).l 0).l 1).l 3).r 2).l 2).r 4).r 0).l 2).l 1).r 4).r 0).l 2).r 1).r 4).r 0).l 1).l 0).r 4).r 3).l 3).l 3).ok :=
  Job.join _ 1 check_llllllrrrllrllrrlllrlrrllrrlrrrllrrlll check_llllllrrrllrllrrlllrlrrllrrlrrrllrrllr

theorem check_llllllrrrllrllrrlllrlrrllrrlrrrllrrlr : ((((((((((((((((((((((((((((((((((((((curveJob false).l 0).l 2).l 1).l 2).l 0).l 1).r 0).r 1).r 3).l 1).l 3).r 4).l 0).l 3).r 4).r 1).l 0).l 1).l 3).r 2).l 2).r 4).r 0).l 2).l 1).r 4).r 0).l 2).r 1).r 4).r 0).l 1).l 0).r 4).r 3).l 3).r 3).ok := by
  apply Job.checked _ 0 0x5
  decide +kernel

theorem check_llllllrrrllrllrrlllrlrrllrrlrrrllrrl : (((((((((((((((((((((((((((((((((((((curveJob false).l 0).l 2).l 1).l 2).l 0).l 1).r 0).r 1).r 3).l 1).l 3).r 4).l 0).l 3).r 4).r 1).l 0).l 1).l 3).r 2).l 2).r 4).r 0).l 2).l 1).r 4).r 0).l 2).r 1).r 4).r 0).l 1).l 0).r 4).r 3).l 3).ok :=
  Job.join _ 3 check_llllllrrrllrllrrlllrlrrllrrlrrrllrrll check_llllllrrrllrllrrlllrlrrllrrlrrrllrrlr

theorem check_llllllrrrllrllrrlllrlrrllrrlrrrllrrr : (((((((((((((((((((((((((((((((((((((curveJob false).l 0).l 2).l 1).l 2).l 0).l 1).r 0).r 1).r 3).l 1).l 3).r 4).l 0).l 3).r 4).r 1).l 0).l 1).l 3).r 2).l 2).r 4).r 0).l 2).l 1).r 4).r 0).l 2).r 1).r 4).r 0).l 1).l 0).r 4).r 3).r 3).ok := by
  apply Job.checked _ 0 0x5
  decide +kernel

theorem check_llllllrrrllrllrrlllrlrrllrrlrrrllrr : ((((((((((((((((((((((((((((((((((((curveJob false).l 0).l 2).l 1).l 2).l 0).l 1).r 0).r 1).r 3).l 1).l 3).r 4).l 0).l 3).r 4).r 1).l 0).l 1).l 3).r 2).l 2).r 4).r 0).l 2).l 1).r 4).r 0).l 2).r 1).r 4).r 0).l 1).l 0).r 4).r 3).ok :=
  Job.join _ 3 check_llllllrrrllrllrrlllrlrrllrrlrrrllrrl check_llllllrrrllrllrrlllrlrrllrrlrrrllrrr

theorem check_llllllrrrllrllrrlllrlrrllrrlrrrllr : (((((((((((((((((((((((((((((((((((curveJob false).l 0).l 2).l 1).l 2).l 0).l 1).r 0).r 1).r 3).l 1).l 3).r 4).l 0).l 3).r 4).r 1).l 0).l 1).l 3).r 2).l 2).r 4).r 0).l 2).l 1).r 4).r 0).l 2).r 1).r 4).r 0).l 1).l 0).r 4).ok :=
  Job.join _ 3 check_llllllrrrllrllrrlllrlrrllrrlrrrllrl check_llllllrrrllrllrrlllrlrrllrrlrrrllrr

theorem check_llllllrrrllrllrrlllrlrrllrrlrrrll : ((((((((((((((((((((((((((((((((((curveJob false).l 0).l 2).l 1).l 2).l 0).l 1).r 0).r 1).r 3).l 1).l 3).r 4).l 0).l 3).r 4).r 1).l 0).l 1).l 3).r 2).l 2).r 4).r 0).l 2).l 1).r 4).r 0).l 2).r 1).r 4).r 0).l 1).l 0).ok :=
  Job.join _ 4 check_llllllrrrllrllrrlllrlrrllrrlrrrlll check_llllllrrrllrllrrlllrlrrllrrlrrrllr

theorem check_llllllrrrllrllrrlllrlrrllrrlrrrlr : ((((((((((((((((((((((((((((((((((curveJob false).l 0).l 2).l 1).l 2).l 0).l 1).r 0).r 1).r 3).l 1).l 3).r 4).l 0).l 3).r 4).r 1).l 0).l 1).l 3).r 2).l 2).r 4).r 0).l 2).l 1).r 4).r 0).l 2).r 1).r 4).r 0).l 1).r 0).ok := by
  apply Job.checked _ 15 0x5318c1018c630480218c6080c6098c131824010253188631026310c6204c6098c60108631804318c0204200210142028200c6018c0098c031801218c13182630480318c1018c431881010c6098c131824018c6010c6218c4080810092948022218c431881318c0218c60102631804318c0204c63008631804084004202840406300c6004c6018c60042431826304c609006318243188631020218c131826304803182630486310c620404080494a4201102300cc6098c6080c6018c409003294c6098c608086310c6204c6304063048402104404c63040631820218c0318013180630024018c6080c6304043180630026300c60048008929008c601886300c4098c0310c60188101003298c1318c0210c6218c031820218c4318063040408108098c6080c6304043180630026300c600480318c1018c608086300c6004c6018c0090011252908046300c431806200c601886300c400480184663180431886300c408064
  decide +kernel

theorem check_llllllrrrllrllrrlllrlrrllrrlrrrl : (((((((((((((((((((((((((((((((((curveJob false).l 0).l 2).l 1).l 2).l 0).l 1).r 0).r 1).r 3).l 1).l 3).r 4).l 0).l 3).r 4).r 1).l 0).l 1).l 3).r 2).l 2).r 4).r 0).l 2).l 1).r 4).r 0).l 2).r 1).r 4).r 0).l 1).ok :=
  Job.join _ 0 check_llllllrrrllrllrrlllrlrrllrrlrrrll check_llllllrrrllrllrrlllrlrrllrrlrrrlr

theorem check_llllllrrrllrllrrlllrlrrllrrlrrrrll : (((((((((((((((((((((((((((((((((((curveJob false).l 0).l 2).l 1).l 2).l 0).l 1).r 0).r 1).r 3).l 1).l 3).r 4).l 0).l 3).r 4).r 1).l 0).l 1).l 3).r 2).l 2).r 4).r 0).l 2).l 1).r 4).r 0).l 2).r 1).r 4).r 0).r 1).l 0).l 4).ok := by
  apply Job.checked _ 11 0x5298c1310c60988031826218c03100031826218c131006304c4318062000131806218c031006304c431806200243180630086300c4018c1318243182620026310c6200c6218c40048031806218c031026304c43182620006300c4318863100131806218c031020098c0310c60188031806218c031001218c13180431806200c6098c0218c0310013188631006310c6200240046331886300c4098c43180620403
  decide +kernel

theorem check_llllllrrrllrllrrlllrlrrllrrlrrrrlrl : ((((((((((((((((((((((((((((((((((((curveJob false).l 0).l 2).l 1).l 2).l 0).l 1).r 0).r 1).r 3).l 1).l 3).r 4).l 0).l 3).r 4).r 1).l 0).l 1).l 3).r 2).l 2).r 4).r 0).l 2).l 1).r 4).r 0).l 2).r 1).r 4).r 0).r 1).l 0).r 4).l 3).ok := by
  apply Job.checked _ 8 0x18c131820318263040031826300c4018c03180131804004c6018c1018c6004c601880090c600d03
  decide +kernel

theorem check_llllllrrrllrllrrlllrlrrllrrlrrrrlrrllll : ((((((((((((((((((((((((((((((((((((((((curveJob false).l 0).l 2).l 1).l 2).l 0).l 1).r 0).r 1).r 3).l 1).l 3).r 4).l 0).l 3).r 4).r 1).l 0).l 1).l 3).r 2).l 2).r 4).r 0).l 2).l 1).r 4).r 0).l 2).r 1).r 4).r 0).r 1).l 0).r 4).r 3).l 3).l 3).l 1).l 0).ok := by
  apply Job.checked _ 14 0x5418c4300c621801318063002431806300263008031886018c430026300c600486300c6004c60100131806218c431820098c0310c6018810104949046310c431826200c621886310c4084c60188630086300c431804080032a1080a02840486310c031886004c6018c0090c6018c0098c1200c6098c1018c1018c031801218c0318013182400446310c6080c6218c4084c601886300c4080824a4823188631026310c620426300c43180620406304c6084c6098c100080184c601886300c4098c43180620406300c6004c609006300c431806204c601886300c4080c601886300c408024
  decide +kernel

theorem check_llllllrrrllrllrrlllrlrrllrrlrrrrlrrlllrl : (((((((((((((((((((((((((((((((((((((((((curveJob false).l 0).l 2).l 1).l 2).l 0).l 1).r 0).r 1).r 3).l 1).l 3).r 4).l 0).l 3).r 4).r 1).l 0).l 1).l 3).r 2).l 2).r 4).r 0).l 2).l 1).r 4).r 0).l 2).r 1).r 4).r 0).r 1).l 0).r 4).r 3).l 3).l 3).l 1).r 0).l 4).ok := by
  apply Job.checked _ 9 0x831806218c031006300c43182620026310c6200c6218c400486300c43188031806218c4004c621806310c0090024a402418c0310c6098803180630086300c4004c6218c4018c431880090c601886300c4018c0310c601880098c131820318c0080801252920041
  decide +kernel

theorem check_llllllrrrllrllrrlllrlrrllrrlrrrrlrrlllrr : (((((((((((((((((((((((((((((((((((((((((curveJob false).l 0).l 2).l 1).l 2).l 0).l 1).r 0).r 1).r 3).l 1).l 3).r 4).l 0).l 3).r 4).r 1).l 0).l 1).l 3).r 2).l 2).r 4).r 0).l 2).l 1).r 4).r 0).l 2).r 1).r 4).r 0).r 1).l 0).r 4).r 3).l 3).l 3).l 1).r 0).r 4).ok := by
  apply Job.checked _ 12 0x21014200142024318263048631820318c1004c63040631820090063180131806300243182630406300c600486304c6080c6018c009020218c13182431806218c0310203188631006310c62002431806218c0218c0310c601026304c431826204003182630486304c6090c6018c020406310c6200c6218c400486300c43180431806218c0204c609886304c4080013180630026300c600486300c6004c601006300c6004c6018c0090c6018c0098c020024018c131824318c1018c60802631820318c620401200c630406300c600486304c6080c6018c0090c6098c1018c031801204043182630486304c6084c6098c108006310c6200c6218c400486300c43180431806218c0204c609886304c408006304c6090c6218c4098c431881000c6218c4018c431880090c60188630086300c431804098c4310c62188100026300c6004c6018c0090c6018c0098c0200c6018c0098c031801218c0318013180400480089290a52920402
  decide +kernel

theorem check_llllllrrrllrllrrlllrlrrllrrlrrrrlrrlllr : ((((((((((((((((((((((((((((((((((((((((curveJob false).l 0).l 2).l 1).l 2).l 0).l 1).r 0).r 1).r 3).l 1).l 3).r 4).l 0).l 3).r 4).r 1).l 0).l 1).l 3).r 2).l 2).r 4).r 0).l 2).l 1).r 4).r 0).l 2).r 1).r 4).r 0).r 1).l 0).r 4).r 3).l 3).l 3).l 1).r 0).ok :=
  Job.join _ 4 check_llllllrrrllrllrrlllrlrrllrrlrrrrlrrlllrl check_llllllrrrllrllrrlllrlrrllrrlrrrrlrrlllrr

theorem check_llllllrrrllrllrrlllrlrrllrrlrrrrlrrlll : (((((((((((((((((((((((((((((((((((((((curveJob false).l 0).l 2).l 1).l 2).l 0).l 1).r 0).r 1).r 3).l 1).l 3).r 4).l 0).l 3).r 4).r 1).l 0).l 1).l 3).r 2).l 2).r 4).r 0).l 2).l 1).r 4).r 0).l 2).r 1).r 4).r 0).r 1).l 0).r 4).r 3).l 3).l 3).l 1).ok :=
  Job.join _ 0 check_llllllrrrllrllrrlllrlrrllrrlrrrrlrrllll check_llllllrrrllrllrrlllrlrrllrrlrrrrlrrlllr

theorem check_llllllrrrllrllrrlllrlrrllrrlrrrrlrrllrl : ((((((((((((((((((((((((((((((((((((((((curveJob false).l 0).l 2).l 1).l 2).l 0).l 1).r 0).r 1).r 3).l 1).l 3).r 4).l 0).l 3).r 4).r 1).l 0).l 1).l 3).r 2).l 2).r 4).r 0).l 2).l 1).r 4).r 0).l 2).r 1).r 4).r 0).r 1).l 0).r 4).r 3).l 3).l 3).r 1).l 0).ok := by
  apply Job.checked _ 12 0x831806218c431880098c0310c601880018c431881318863102031826218c031000098c1310c6200c60188631001218c0310c6010c6018863008131886218c4310200092949002418c431881318863102031826218c03100031806218c031026310c620406304c4318062000131826218c4018c1310c62002412446300c43180431806218c0204c621886300c4318040800131806218c031026310c620406300c43180620406300c431806204c6218c4080c6018c0098c120024
  decide +kernel

theorem check_llllllrrrllrllrrlllrlrrllrrlrrrrlrrllrrl : (((((((((((((((((((((((((((((((((((((((((curveJob false).l 0).l 2).l 1).l 2).l 0).l 1).r 0).r 1).r 3).l 1).l 3).r 4).l 0).l 3).r 4).r 1).l 0).l 1).l 3).r 2).l 2).r 4).r 0).l 2).l 1).r 4).r 0).l 2).r 1).r 4).r 0).r 1).l 0).r 4).r 3).l 3).l 3).r 1).r 0).l 4).ok := by
  apply Job.checked _ 9 0x2101410c601886304c4018c0310c601880098c4318803188631001218c0310c6200c6018863100131886018c430024018c0310c60988031806218c1310013188631006310c62002431806218c4018c0310c620026310c031886004800892948402
  decide +kernel

theorem check_llllllrrrllrllrrlllrlrrllrrlrrrrlrrllrrr : (((((((((((((((((((((((((((((((((((((((((curveJob false).l 0).l 2).l 1).l 2).l 0).l 1).r 0).r 1).r 3).l 1).l 3).r 4).l 0).l 3).r 4).r 1).l 0).l 1).l 3).r 2).l 2).r 4).r 0).l 2).l 1).r 4).r 0).l 2).r 1).r 4).r 0).r 1).l 0).r 4).r 3).l 3).l 3).r 1).r 0).r 4).ok := by
  apply Job.checked _ 12 0x8420204202042028090c6098c1218c4318813188631026310c620420018c6200c63008131806218c031026304c43182620400218c431881318863102031806218c0218c0310c6010203182630426304c608006300c6004803188631026310c620406300c43180431806218c020406304c6204c6098c1000c6018c009001318063002630086304c601006300c6004c6010c6300263008009006304c6090c63040631820098c6080c630401200c63008631804098c1318203182431806218c431880084043182630406300c43180620406304c6080c6098c100086310c6200c6218c4004c6018c009006304c6080c601886300c4080c6098c1018c131820010c6218c4018c1310c620026300c62180120026300c6004c6010c6018c0098c0200c6018c0098c1218c03180131804004800892948402
  decide +kernel

theorem check_llllllrrrllrllrrlllrlrrllrrlrrrrlrrllrr : ((((((((((((((((((((((((((((((((((((((((curveJob false).l 0).l 2).l 1).l 2).l 0).l 1).r 0).r 1).r 3).l 1).l 3).r 4).l 0).l 3).r 4).r 1).l 0).l 1).l 3).r 2).l 2).r 4).r 0).l 2).l 1).r 4).r 0).l 2).r 1).r 4).r 0).r 1).l 0).r 4).r 3).l 3).l 3).r 1).r 0).ok :=
  Job.join _ 4 check_llllllrrrllrllrrlllrlrrllrrlrrrrlrrllrrl check_llllllrrrllrllrrlllrlrrllrrlrrrrlrrllrrr

theorem check_llllllrrrllrllrrlllrlrrllrrlrrrrlrrllr : (((((((((((((((((((((((((((((((((((((((curveJob false).l 0).l 2).l 1).l 2).l 0).l 1).r 0).r 1).r 3).l 1).l 3).r 4).l 0).l 3).r 4).r 1).l 0).l 1).l 3).r 2).l 2).r 4).r 0).l 2).l 1).r 4).r 0).l 2).r 1).r 4).r 0).r 1).l 0).r 4).r 3).l 3).l 3).r 1).ok :=
  Job.join _ 0 check_llllllrrrllrllrrlllrlrrllrrlrrrrlrrllrl check_llllllrrrllrllrrlllrlrrllrrlrrrrlrrllrr

theorem check_llllllrrrllrllrrlllrlrrllrrlrrrrlrrll : ((((((((((((((((((((((((((((((((((((((curveJob false).l 0).l 2).l 1).l 2).l 0).l 1).r 0).r 1).r 3).l 1).l 3).r 4).l 0).l 3).r 4).r 1).l 0).l 1).l 3).r 2).l 2).r 4).r 0).l 2).l 1).r 4).r 0).l 2).r 1).r 4).r 0).r 1).l 0).r 4).r 3).l 3).l 3).ok :=
  Job.join _ 1 check_llllllrrrllrllrrlllrlrrllrrlrrrrlrrlll check_llllllrrrllrllrrlllrlrrllrrlrrrrlrrllr

theorem check_llllllrrrllrllrrlllrlrrllrrlrrrrlrrlr : ((((((((((((((((((((((((((((((((((((((curveJob false).l 0).l 2).l 1).l 2).l 0).l 1).r 0).r 1).r 3).l 1).l 3).r 4).l 0).l 3).r 4).r 1).l 0).l 1).l 3).r 2).l 2).r 4).r 0).l 2).l 1).r 4).r 0).l 2).r 1).r 4).r 0).r 1).l 0).r 4).r 3).l 3).r 3).ok := by
  apply Job.checked _ 0 0x5
  decide +kernel

theorem check_llllllrrrllrllrrlllrlrrllrrlrrrrlrrl : (((((((((((((((((((((((((((((((((((((curveJob false).l 0).l 2).l 1).l 2).l 0).l 1).r 0).r 1).r 3).l 1).l 3).r 4).l 0).l 3).r 4).r 1).l 0).l 1).l 3).r 2).l 2).r 4).r 0).l 2).l 1).r 4).r 0).l 2).r 1).r 4).r 0).r 1).l 0).r 4).r 3).l 3).ok :=
  Job.join _ 3 check_llllllrrrllrllrrlllrlrrllrrlrrrrlrrll check_llllllrrrllrllrrlllrlrrllrrlrrrrlrrlr

theorem check_llllllrrrllrllrrlllrlrrllrrlrrrrlrrr : (((((((((((((((((((((((((((((((((((((curveJob false).l 0).l 2).l 1).l 2).l 0).l 1).r 0).r 1).r 3).l 1).l 3).r 4).l 0).l 3).r 4).r 1).l 0).l 1).l 3).r 2).l 2).r 4).r 0).l 2).l 1).r 4).r 0).l 2).r 1).r 4).r 0).r 1).l 0).r 4).r 3).r 3).ok := by
  apply Job.checked _ 0 0x5
  decide +kernel

theorem check_llllllrrrllrllrrlllrlrrllrrlrrrrlrr : ((((((((((((((((((((((((((((((((((((curveJob false).l 0).l 2).l 1).l 2).l 0).l 1).r 0).r 1).r 3).l 1).l 3).r 4).l 0).l 3).r 4).r 1).l 0).l 1).l 3).r 2).l 2).r 4).r 0).l 2).l 1).r 4).r 0).l 2).r 1).r 4).r 0).r 1).l 0).r 4).r 3).ok :=
  Job.join _ 3 check_llllllrrrllrllrrlllrlrrllrrlrrrrlrrl check_llllllrrrllrllrrlllrlrrllrrlrrrrlrrr

theorem check_llllllrrrllrllrrlllrlrrllrrlrrrrlr : (((((((((((((((((((((((((((((((((((curveJob false).l 0).l 2).l 1).l 2).l 0).l 1).r 0).r 1).r 3).l 1).l 3).r 4).l 0).l 3).r 4).r 1).l 0).l 1).l 3).r 2).l 2).r 4).r 0).l 2).l 1).r 4).r 0).l 2).r 1).r 4).r 0).r 1).l 0).r 4).ok :=
  Job.join _ 3 check_llllllrrrllrllrrlllrlrrllrrlrrrrlrl check_llllllrrrllrllrrlllrlrrllrrlrrrrlrr

theorem check_llllllrrrllrllrrlllrlrrllrrlrrrrl : ((((((((((((((((((((((((((((((((((curveJob false).l 0).l 2).l 1).l 2).l 0).l 1).r 0).r 1).r 3).l 1).l 3).r 4).l 0).l 3).r 4).r 1).l 0).l 1).l 3).r 2).l 2).r 4).r 0).l 2).l 1).r 4).r 0).l 2).r 1).r 4).r 0).r 1).l 0).ok :=
  Job.join _ 4 check_llllllrrrllrllrrlllrlrrllrrlrrrrll check_llllllrrrllrllrrlllrlrrllrrlrrrrlr

end StatePeaks.Proof.PlanarProof.NearRangeTree
