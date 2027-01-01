module

public import PeakReview.PlanarProof.CurveCheck

/-!
NearRange enclosure, leaves 4760 through 9419 of 45992.
Each natural literal stores five-bit instructions in preorder, low bits first.
A branch consumes both children. Each terminal requires its exact leaf check.
-/

@[expose] public section

namespace StatePeaks.Proof.PlanarProof.NearRangeTree
open StatePeaks.Proof.CorrectionProof

set_option maxHeartbeats 12000000
set_option maxRecDepth 16384

theorem check_llllllrrrllrllrllrrlrrllrrrlrrl : ((((((((((((((((((((((((((((((((curveJob false).l 0).l 2).l 1).l 2).l 0).l 1).r 0).r 1).r 3).l 1).l 3).r 4).l 0).l 3).r 4).l 1).l 0).r 2).r 4).l 2).r 0).r 1).l 2).l 3).r 4).r 0).r 1).l 2).r 4).r 0).l 1).ok := by
  apply Job.checked _ 10 0x2104420804208042088210c601826300c1218c4094a1294c62042818c05284a531806218c40042818c063182031801318c1018c0090a540c603182630486310c62040129425299000850318082
  decide +kernel

theorem check_llllllrrrllrllrllrrlrrllrrrlrrrl : (((((((((((((((((((((((((((((((((curveJob false).l 0).l 2).l 1).l 2).l 0).l 1).r 0).r 1).r 3).l 1).l 3).r 4).l 0).l 3).r 4).l 1).l 0).r 2).r 4).l 2).r 0).r 1).l 2).l 3).r 4).r 0).r 1).l 2).r 4).r 0).r 1).l 3).ok := by
  apply Job.checked _ 18 0x210442088410a101420420282208509420420280a028404843182630486318c1200c6098c131824010a1018c13182428026310c6204c6218c4098c4284203180631026300c620406300c600486300c6010c6010a1080c630023488c6098c4098c431881018c4318813188631020018c0318013180630020218c6000c6010c6018c1018c0200c6018c0010a1098c6004694804031806218c031006300c43180620006300c6200c6218c4000a1090c600ca128406310c93008131806218c131005080c6218c428005004c6218c031006300c431804018c0310c60188028425094202090822083
  decide +kernel

theorem check_llllllrrrllrllrllrrlrrllrrrlrrrrlll : ((((((((((((((((((((((((((((((((((((curveJob false).l 0).l 2).l 1).l 2).l 0).l 1).r 0).r 1).r 3).l 1).l 3).r 4).l 0).l 3).r 4).l 1).l 0).r 2).r 4).l 2).r 0).r 1).l 2).l 3).r 4).r 0).r 1).l 2).r 4).r 0).r 1).r 3).l 3).l 0).l 1).ok := by
  apply Job.checked _ 0 0x5
  decide +kernel

theorem check_llllllrrrllrllrllrrlrrllrrrlrrrrllrl : (((((((((((((((((((((((((((((((((((((curveJob false).l 0).l 2).l 1).l 2).l 0).l 1).r 0).r 1).r 3).l 1).l 3).r 4).l 0).l 3).r 4).l 1).l 0).r 2).r 4).l 2).r 0).r 1).l 2).l 3).r 4).r 0).r 1).l 2).r 4).r 0).r 1).r 3).l 3).l 0).r 1).l 1).ok := by
  apply Job.checked _ 0 0x5
  decide +kernel

theorem check_llllllrrrllrllrllrrlrrllrrrlrrrrllrrll : (((((((((((((((((((((((((((((((((((((((curveJob false).l 0).l 2).l 1).l 2).l 0).l 1).r 0).r 1).r 3).l 1).l 3).r 4).l 0).l 3).r 4).l 1).l 0).r 2).r 4).l 2).r 0).r 1).l 2).l 3).r 4).r 0).r 1).l 2).r 4).r 0).r 1).r 3).l 3).l 0).r 1).r 1).l 3).l 4).ok := by
  apply Job.checked _ 11 0x21014050809108090a6304c6080c6098c1000c6018c0090c621806310c620026300c600480318863100630086310c6200c60100508529008c6218c4098c031006300c4318802842431806218c03102631086310c43188620406300c43180431886200a108062
  decide +kernel

theorem check_llllllrrrllrllrllrrlrrllrrrlrrrrllrrlrllll : (((((((((((((((((((((((((((((((((((((((((((curveJob false).l 0).l 2).l 1).l 2).l 0).l 1).r 0).r 1).r 3).l 1).l 3).r 4).l 0).l 3).r 4).l 1).l 0).r 2).r 4).l 2).r 0).r 1).l 2).l 3).r 4).r 0).r 1).l 2).r 4).r 0).r 1).r 3).l 3).l 0).r 1).r 1).l 3).r 4).l 3).l 2).l 0).l 4).ok := by
  apply Job.checked _ 9 0x18c13180431806200c6018c0098c1218c0310013188631006310c6200243188631006310c620026300c600480294023180621886300c431026300c431804018c1310c60188001421
  decide +kernel

theorem check_llllllrrrllrllrllrrlrrllrrrlrrrrllrrlrlllrl : ((((((((((((((((((((((((((((((((((((((((((((curveJob false).l 0).l 2).l 1).l 2).l 0).l 1).r 0).r 1).r 3).l 1).l 3).r 4).l 0).l 3).r 4).l 1).l 0).r 2).r 4).l 2).r 0).r 1).l 2).l 3).r 4).r 0).r 1).l 2).r 4).r 0).r 1).r 3).l 3).l 0).r 1).r 1).l 3).r 4).l 3).l 2).l 0).r 4).l 2).ok := by
  apply Job.checked _ 2 0x14a129420
  decide +kernel

theorem check_llllllrrrllrllrllrrlrrllrrrlrrrrllrrlrlllrrl : (((((((((((((((((((((((((((((((((((((((((((((curveJob false).l 0).l 2).l 1).l 2).l 0).l 1).r 0).r 1).r 3).l 1).l 3).r 4).l 0).l 3).r 4).l 1).l 0).r 2).r 4).l 2).r 0).r 1).l 2).l 3).r 4).r 0).r 1).l 2).r 4).r 0).r 1).r 3).l 3).l 0).r 1).r 1).l 3).r 4).l 3).l 2).l 0).r 4).r 2).l 1).ok := by
  apply Job.checked _ 16 0x14c609886300c4018c0310c601881098c0310c6218c408406310c601881318263040022524118c0310c60188131826304003180630024018c0310c60188131806218c0310213188631026310c62042031806218c031026300c60840431826218c4018c0310c608026310c03188600480098c03180131824318c0098c0200c6018c430026300c600486300c6004c609001218c031801318c0090c6018c0098c0200c621806310c0098c031801218c03180131824004c60188631006300c4318800900948046300c43180431806218c0204c609886304c4080c601886300c4098c43188100086300c43180431806218c0204c609886310c4080c6098c1018c1018c031801200c6018c0098c0218c13100400ca1
  decide +kernel

theorem check_llllllrrrllrllrllrrlrrllrrrlrrrrllrrlrlllrrrl : ((((((((((((((((((((((((((((((((((((((((((((((curveJob false).l 0).l 2).l 1).l 2).l 0).l 1).r 0).r 1).r 3).l 1).l 3).r 4).l 0).l 3).r 4).l 1).l 0).r 2).r 4).l 2).r 0).r 1).l 2).l 3).r 4).r 0).r 1).l 2).r 4).r 0).r 1).r 3).l 3).l 0).r 1).r 1).l 3).r 4).l 3).l 2).l 0).r 4).r 2).r 1).l 0).ok := by
  apply Job.checked _ 9 0x14c601886218c0310c601026300c43182620406300c431806204c6218c408006300c43180431806218c0204c609886304c4080c6098c1018c1018c03180120026300c6004c6010c601880318063002630086304c400483
  decide +kernel

theorem check_llllllrrrllrllrllrrlrrllrrrlrrrrllrrlrlllrrrr : ((((((((((((((((((((((((((((((((((((((((((((((curveJob false).l 0).l 2).l 1).l 2).l 0).l 1).r 0).r 1).r 3).l 1).l 3).r 4).l 0).l 3).r 4).l 1).l 0).r 2).r 4).l 2).r 0).r 1).l 2).l 3).r 4).r 0).r 1).l 2).r 4).r 0).r 1).r 3).l 3).l 0).r 1).r 1).l 3).r 4).l 3).l 2).l 0).r 4).r 2).r 1).r 0).ok := by
  apply Job.checked _ 15 0x14c60188630086310c43188620426310c43180621881018c0310c6018813188631020018c4310c62188131886218c4310213180621886300c431804080c601886304c4098c0310c60188100026300c6004c6010c6098c0200c6018c0098c1218c13180400486300c6004c6090c6098c0200c6018c0098c1218c131804004c60188631006300c431880090034a402298c4310c62188131886218c0310c4084c60188630086300c431804080c6098c1098c131820018c031801200c609886304c4098c0310c601881018c0310c601881018c131881318263040022524118c13188131826304003180630024004c6018c0098c1218c131824018c031801318243182630080090c6018c0098c1218c131824018c031801318243182630080098c0310c6200c6018863100120129008613180621886300c431026300c43180620406300c43188631001014c60988631006300c431880098c4300c621801218c4300c62180131806300240252010c24
  decide +kernel

theorem check_llllllrrrllrllrllrrlrrllrrrlrrrrllrrlrlllrrr : (((((((((((((((((((((((((((((((((((((((((((((curveJob false).l 0).l 2).l 1).l 2).l 0).l 1).r 0).r 1).r 3).l 1).l 3).r 4).l 0).l 3).r 4).l 1).l 0).r 2).r 4).l 2).r 0).r 1).l 2).l 3).r 4).r 0).r 1).l 2).r 4).r 0).r 1).r 3).l 3).l 0).r 1).r 1).l 3).r 4).l 3).l 2).l 0).r 4).r 2).r 1).ok :=
  Job.join _ 0 check_llllllrrrllrllrllrrlrrllrrrlrrrrllrrlrlllrrrl check_llllllrrrllrllrllrrlrrllrrrlrrrrllrrlrlllrrrr

theorem check_llllllrrrllrllrllrrlrrllrrrlrrrrllrrlrlllrr : ((((((((((((((((((((((((((((((((((((((((((((curveJob false).l 0).l 2).l 1).l 2).l 0).l 1).r 0).r 1).r 3).l 1).l 3).r 4).l 0).l 3).r 4).l 1).l 0).r 2).r 4).l 2).r 0).r 1).l 2).l 3).r 4).r 0).r 1).l 2).r 4).r 0).r 1).r 3).l 3).l 0).r 1).r 1).l 3).r 4).l 3).l 2).l 0).r 4).r 2).ok :=
  Job.join _ 1 check_llllllrrrllrllrllrrlrrllrrrlrrrrllrrlrlllrrl check_llllllrrrllrllrllrrlrrllrrrlrrrrllrrlrlllrrr

theorem check_llllllrrrllrllrllrrlrrllrrrlrrrrllrrlrlllr : (((((((((((((((((((((((((((((((((((((((((((curveJob false).l 0).l 2).l 1).l 2).l 0).l 1).r 0).r 1).r 3).l 1).l 3).r 4).l 0).l 3).r 4).l 1).l 0).r 2).r 4).l 2).r 0).r 1).l 2).l 3).r 4).r 0).r 1).l 2).r 4).r 0).r 1).r 3).l 3).l 0).r 1).r 1).l 3).r 4).l 3).l 2).l 0).r 4).ok :=
  Job.join _ 2 check_llllllrrrllrllrllrrlrrllrrrlrrrrllrrlrlllrl check_llllllrrrllrllrllrrlrrllrrrlrrrrllrrlrlllrr

theorem check_llllllrrrllrllrllrrlrrllrrrlrrrrllrrlrlll : ((((((((((((((((((((((((((((((((((((((((((curveJob false).l 0).l 2).l 1).l 2).l 0).l 1).r 0).r 1).r 3).l 1).l 3).r 4).l 0).l 3).r 4).l 1).l 0).r 2).r 4).l 2).r 0).r 1).l 2).l 3).r 4).r 0).r 1).l 2).r 4).r 0).r 1).r 3).l 3).l 0).r 1).r 1).l 3).r 4).l 3).l 2).l 0).ok :=
  Job.join _ 4 check_llllllrrrllrllrllrrlrrllrrrlrrrrllrrlrllll check_llllllrrrllrllrllrrlrrllrrrlrrrrllrrlrlllr

theorem check_llllllrrrllrllrllrrlrrllrrrlrrrrllrrlrllrl : (((((((((((((((((((((((((((((((((((((((((((curveJob false).l 0).l 2).l 1).l 2).l 0).l 1).r 0).r 1).r 3).l 1).l 3).r 4).l 0).l 3).r 4).l 1).l 0).r 2).r 4).l 2).r 0).r 1).l 2).l 3).r 4).r 0).r 1).l 2).r 4).r 0).r 1).r 3).l 3).l 0).r 1).r 1).l 3).r 4).l 3).l 2).r 0).l 4).ok := by
  apply Job.checked _ 11 0x25214a489490204a406224c031026300c431806204004a42948409481244a40620409300c431806204c601886300c4080014980930086300c60100948126004c6010c6098c1200244a4823188631006310c620026300c600486300c6004c609006310c6200c6218c4004c6018c0090c6018c0098c12002948046304c6080c6018803188630406300c4004804a48949029300c44980620406304c6080c6098c1000c6018c00900930126004c6010c6300263048022446300c431806204c601886300c4080c601886300c4098c431881000c6218c4018c031004014214a402
  decide +kernel

theorem check_llllllrrrllrllrllrrlrrllrrrlrrrrllrrlrllrrl : ((((((((((((((((((((((((((((((((((((((((((((curveJob false).l 0).l 2).l 1).l 2).l 0).l 1).r 0).r 1).r 3).l 1).l 3).r 4).l 0).l 3).r 4).l 1).l 0).r 2).r 4).l 2).r 0).r 1).l 2).l 3).r 4).r 0).r 1).l 2).r 4).r 0).r 1).r 3).l 3).l 0).r 1).r 1).l 3).r 4).l 3).l 2).r 0).r 4).l 2).ok := by
  apply Job.checked _ 1 0x2520
  decide +kernel

theorem check_llllllrrrllrllrllrrlrrllrrrlrrrrllrrlrllrrrll : ((((((((((((((((((((((((((((((((((((((((((((((curveJob false).l 0).l 2).l 1).l 2).l 0).l 1).r 0).r 1).r 3).l 1).l 3).r 4).l 0).l 3).r 4).l 1).l 0).r 2).r 4).l 2).r 0).r 1).l 2).l 3).r 4).r 0).r 1).l 2).r 4).r 0).r 1).r 3).l 3).l 0).r 1).r 1).l 3).r 4).l 3).l 2).r 0).r 4).r 2).l 1).l 1).ok := by
  apply Job.checked _ 0 0x5
  decide +kernel

theorem check_llllllrrrllrllrllrrlrrllrrrlrrrrllrrlrllrrrlrll : ((((((((((((((((((((((((((((((((((((((((((((((((curveJob false).l 0).l 2).l 1).l 2).l 0).l 1).r 0).r 1).r 3).l 1).l 3).r 4).l 0).l 3).r 4).l 1).l 0).r 2).r 4).l 2).r 0).r 1).l 2).l 3).r 4).r 0).r 1).l 2).r 4).r 0).r 1).r 3).l 3).l 0).r 1).r 1).l 3).r 4).l 3).l 2).r 0).r 4).r 2).l 1).r 1).l 0).l 4).ok := by
  apply Job.checked _ 9 0x6300c431806204c609886304c4000c609886304c4018c4318062040031806218c031026300c43180620406300c431806204c609886304c4000013180630086300c601006300c6010c6098c12002431806218c031026310c620406300c4318863100131886300c408026300c43188031826218c4004804a402
  decide +kernel

theorem check_llllllrrrllrllrllrrlrrllrrrlrrrrllrrlrllrrrlrlrl : (((((((((((((((((((((((((((((((((((((((((((((((((curveJob false).l 0).l 2).l 1).l 2).l 0).l 1).r 0).r 1).r 3).l 1).l 3).r 4).l 0).l 3).r 4).l 1).l 0).r 2).r 4).l 2).r 0).r 1).l 2).l 3).r 4).r 0).r 1).l 2).r 4).r 0).r 1).r 3).l 3).l 0).r 1).r 1).l 3).r 4).l 3).l 2).r 0).r 4).r 2).l 1).r 1).l 0).r 4).l 2).ok := by
  apply Job.checked _ 1 0x2520
  decide +kernel

theorem check_llllllrrrllrllrllrrlrrllrrrlrrrrllrrlrllrrrlrlrrll : (((((((((((((((((((((((((((((((((((((((((((((((((((curveJob false).l 0).l 2).l 1).l 2).l 0).l 1).r 0).r 1).r 3).l 1).l 3).r 4).l 0).l 3).r 4).l 1).l 0).r 2).r 4).l 2).r 0).r 1).l 2).l 3).r 4).r 0).r 1).l 2).r 4).r 0).r 1).r 3).l 3).l 0).r 1).r 1).l 3).r 4).l 3).l 2).r 0).r 4).r 2).l 1).r 1).l 0).r 4).r 2).l 0).l 4).ok := by
  apply Job.checked _ 11 0x5318063002630086300c4018c031801318243180620026310c6200c6218c4004861a446310c4318062188131806218c03102000ca6300c6004c6090c6098c0200c6018c0098c1218c131804004c60988631006304c431880090c820d2231806218c031026304c608006318013182020061
  decide +kernel

theorem check_llllllrrrllrllrllrrlrrllrrrlrrrrllrrlrllrrrlrlrrlrlll : ((((((((((((((((((((((((((((((((((((((((((((((((((((((curveJob false).l 0).l 2).l 1).l 2).l 0).l 1).r 0).r 1).r 3).l 1).l 3).r 4).l 0).l 3).r 4).l 1).l 0).r 2).r 4).l 2).r 0).r 1).l 2).l 3).r 4).r 0).r 1).l 2).r 4).r 0).r 1).r 3).l 3).l 0).r 1).r 1).l 3).r 4).l 3).l 2).r 0).r 4).r 2).l 1).r 1).l 0).r 4).r 2).l 0).r 4).l 1).l 3).l 0).ok := by
  apply Job.checked _ 12 0x18c13182142020401080a02442028091080a0282208840504410214a489480c40a5244a42620409480c4311260188630081018c0318213182630400318063002402520310c9218813188622520310c4084c60188630086300c431804080c6098c1098c131820018c031801200223180331806218c031026300c43180620426310c6204c6218c4084044a482
  decide +kernel

theorem check_llllllrrrllrllrllrrlrrllrrrlrrrrllrrlrllrrrlrlrrlrllrl : (((((((((((((((((((((((((((((((((((((((((((((((((((((((curveJob false).l 0).l 2).l 1).l 2).l 0).l 1).r 0).r 1).r 3).l 1).l 3).r 4).l 0).l 3).r 4).l 1).l 0).r 2).r 4).l 2).r 0).r 1).l 2).l 3).r 4).r 0).r 1).l 2).r 4).r 0).r 1).r 3).l 3).l 0).r 1).r 1).l 3).r 4).l 3).l 2).r 0).r 4).r 2).l 1).r 1).l 0).r 4).r 2).l 0).r 4).l 1).l 3).r 0).l 2).ok := by
  apply Job.checked _ 1 0x2524
  decide +kernel

theorem check_llllllrrrllrllrllrrlrrllrrrlrrrrllrrlrllrrrlrlrrlrllrrl : ((((((((((((((((((((((((((((((((((((((((((((((((((((((((curveJob false).l 0).l 2).l 1).l 2).l 0).l 1).r 0).r 1).r 3).l 1).l 3).r 4).l 0).l 3).r 4).l 1).l 0).r 2).r 4).l 2).r 0).r 1).l 2).l 3).r 4).r 0).r 1).l 2).r 4).r 0).r 1).r 3).l 3).l 0).r 1).r 1).l 3).r 4).l 3).l 2).r 0).r 4).r 2).l 1).r 1).l 0).r 4).r 2).l 0).r 4).l 1).l 3).r 0).r 2).l 3).ok := by
  apply Job.checked _ 2 0x6304c4
  decide +kernel

theorem check_llllllrrrllrllrllrrlrrllrrrlrrrrllrrlrllrrrlrlrrlrllrrrl : (((((((((((((((((((((((((((((((((((((((((((((((((((((((((curveJob false).l 0).l 2).l 1).l 2).l 0).l 1).r 0).r 1).r 3).l 1).l 3).r 4).l 0).l 3).r 4).l 1).l 0).r 2).r 4).l 2).r 0).r 1).l 2).l 3).r 4).r 0).r 1).l 2).r 4).r 0).r 1).r 3).l 3).l 0).r 1).r 1).l 3).r 4).l 3).l 2).r 0).r 4).r 2).l 1).r 1).l 0).r 4).r 2).l 0).r 4).l 1).l 3).r 0).r 2).r 3).l 4).ok := by
  apply Job.checked _ 7 0x6300c431806204c601886300c4080c621806310c0090c621806310c620026300c6004803182630426304c608406300c43180620406304c6080c6098c100086304c6084c6098c1000c6018c009001
  decide +kernel

theorem check_llllllrrrllrllrllrrlrrllrrrlrrrrllrrlrllrrrlrlrrlrllrrrrl : ((((((((((((((((((((((((((((((((((((((((((((((((((((((((((curveJob false).l 0).l 2).l 1).l 2).l 0).l 1).r 0).r 1).r 3).l 1).l 3).r 4).l 0).l 3).r 4).l 1).l 0).r 2).r 4).l 2).r 0).r 1).l 2).l 3).r 4).r 0).r 1).l 2).r 4).r 0).r 1).r 3).l 3).l 0).r 1).r 1).l 3).r 4).l 3).l 2).r 0).r 4).r 2).l 1).r 1).l 0).r 4).r 2).l 0).r 4).l 1).l 3).r 0).r 2).r 3).r 4).l 1).ok := by
  apply Job.checked _ 14 0x20c6218c4098c6080c6010c63040630481018c0310c60188031806218c131001218c4310c6218813180621886300c43102131806218c0218c0310c6010200092949002418c431881318c1018c1218c6080c60902031806218c131006300c4318062002412448298c1310c60988131806218c03102031806218c0310203182631026304c6080041892920801318063002331886300c4098c431881018c0310c601881018c1310c60988031826218c131000318263040630480098c1190a6304c431826204c601886300c4080c6018c0098c1200c6218c4098c131820018c031801218c0318013182400466300c600466310c6204c6218c4084c601886300c408080
  decide +kernel

theorem check_llllllrrrllrllrllrrlrrllrrrlrrrrllrrlrllrrrlrlrrlrllrrrrr : ((((((((((((((((((((((((((((((((((((((((((((((((((((((((((curveJob false).l 0).l 2).l 1).l 2).l 0).l 1).r 0).r 1).r 3).l 1).l 3).r 4).l 0).l 3).r 4).l 1).l 0).r 2).r 4).l 2).r 0).r 1).l 2).l 3).r 4).r 0).r 1).l 2).r 4).r 0).r 1).r 3).l 3).l 0).r 1).r 1).l 3).r 4).l 3).l 2).r 0).r 4).r 2).l 1).r 1).l 0).r 4).r 2).l 0).r 4).l 1).l 3).r 0).r 2).r 3).r 4).r 1).ok := by
  apply Job.checked _ 13 0x84110131886310263180131804318c1018c120406310c6200c6218c400486300c431806200c6098c1218c13100131886018c430024018c431881318c1018c1218c6080c6010203188631006300c431880090c6218c4098c031006310c6204c601880098c4318803188631001200224a4294840231806300233188631026310c620406304c43180620006310c6204c6218c4080c601886300c4080263046431806218c031026310c620406300c43180620406304c431826204c601886300c4080c601886300c408026300c600466310c6204c6218c4084c601886300c408080
  decide +kernel

theorem check_llllllrrrllrllrllrrlrrllrrrlrrrrllrrlrllrrrlrlrrlrllrrrr : (((((((((((((((((((((((((((((((((((((((((((((((((((((((((curveJob false).l 0).l 2).l 1).l 2).l 0).l 1).r 0).r 1).r 3).l 1).l 3).r 4).l 0).l 3).r 4).l 1).l 0).r 2).r 4).l 2).r 0).r 1).l 2).l 3).r 4).r 0).r 1).l 2).r 4).r 0).r 1).r 3).l 3).l 0).r 1).r 1).l 3).r 4).l 3).l 2).r 0).r 4).r 2).l 1).r 1).l 0).r 4).r 2).l 0).r 4).l 1).l 3).r 0).r 2).r 3).r 4).ok :=
  Job.join _ 1 check_llllllrrrllrllrllrrlrrllrrrlrrrrllrrlrllrrrlrlrrlrllrrrrl check_llllllrrrllrllrllrrlrrllrrrlrrrrllrrlrllrrrlrlrrlrllrrrrr

theorem check_llllllrrrllrllrllrrlrrllrrrlrrrrllrrlrllrrrlrlrrlrllrrr : ((((((((((((((((((((((((((((((((((((((((((((((((((((((((curveJob false).l 0).l 2).l 1).l 2).l 0).l 1).r 0).r 1).r 3).l 1).l 3).r 4).l 0).l 3).r 4).l 1).l 0).r 2).r 4).l 2).r 0).r 1).l 2).l 3).r 4).r 0).r 1).l 2).r 4).r 0).r 1).r 3).l 3).l 0).r 1).r 1).l 3).r 4).l 3).l 2).r 0).r 4).r 2).l 1).r 1).l 0).r 4).r 2).l 0).r 4).l 1).l 3).r 0).r 2).r 3).ok :=
  Job.join _ 4 check_llllllrrrllrllrllrrlrrllrrrlrrrrllrrlrllrrrlrlrrlrllrrrl check_llllllrrrllrllrllrrlrrllrrrlrrrrllrrlrllrrrlrlrrlrllrrrr

theorem check_llllllrrrllrllrllrrlrrllrrrlrrrrllrrlrllrrrlrlrrlrllrr : (((((((((((((((((((((((((((((((((((((((((((((((((((((((curveJob false).l 0).l 2).l 1).l 2).l 0).l 1).r 0).r 1).r 3).l 1).l 3).r 4).l 0).l 3).r 4).l 1).l 0).r 2).r 4).l 2).r 0).r 1).l 2).l 3).r 4).r 0).r 1).l 2).r 4).r 0).r 1).r 3).l 3).l 0).r 1).r 1).l 3).r 4).l 3).l 2).r 0).r 4).r 2).l 1).r 1).l 0).r 4).r 2).l 0).r 4).l 1).l 3).r 0).r 2).ok :=
  Job.join _ 3 check_llllllrrrllrllrllrrlrrllrrrlrrrrllrrlrllrrrlrlrrlrllrrl check_llllllrrrllrllrllrrlrrllrrrlrrrrllrrlrllrrrlrlrrlrllrrr

theorem check_llllllrrrllrllrllrrlrrllrrrlrrrrllrrlrllrrrlrlrrlrllr : ((((((((((((((((((((((((((((((((((((((((((((((((((((((curveJob false).l 0).l 2).l 1).l 2).l 0).l 1).r 0).r 1).r 3).l 1).l 3).r 4).l 0).l 3).r 4).l 1).l 0).r 2).r 4).l 2).r 0).r 1).l 2).l 3).r 4).r 0).r 1).l 2).r 4).r 0).r 1).r 3).l 3).l 0).r 1).r 1).l 3).r 4).l 3).l 2).r 0).r 4).r 2).l 1).r 1).l 0).r 4).r 2).l 0).r 4).l 1).l 3).r 0).ok :=
  Job.join _ 2 check_llllllrrrllrllrllrrlrrllrrrlrrrrllrrlrllrrrlrlrrlrllrl check_llllllrrrllrllrllrrlrrllrrrlrrrrllrrlrllrrrlrlrrlrllrr

theorem check_llllllrrrllrllrllrrlrrllrrrlrrrrllrrlrllrrrlrlrrlrll : (((((((((((((((((((((((((((((((((((((((((((((((((((((curveJob false).l 0).l 2).l 1).l 2).l 0).l 1).r 0).r 1).r 3).l 1).l 3).r 4).l 0).l 3).r 4).l 1).l 0).r 2).r 4).l 2).r 0).r 1).l 2).l 3).r 4).r 0).r 1).l 2).r 4).r 0).r 1).r 3).l 3).l 0).r 1).r 1).l 3).r 4).l 3).l 2).r 0).r 4).r 2).l 1).r 1).l 0).r 4).r 2).l 0).r 4).l 1).l 3).ok :=
  Job.join _ 0 check_llllllrrrllrllrllrrlrrllrrrlrrrrllrrlrllrrrlrlrrlrlll check_llllllrrrllrllrllrrlrrllrrrlrrrrllrrlrllrrrlrlrrlrllr

theorem check_llllllrrrllrllrllrrlrrllrrrlrrrrllrrlrllrrrlrlrrlrlr : (((((((((((((((((((((((((((((((((((((((((((((((((((((curveJob false).l 0).l 2).l 1).l 2).l 0).l 1).r 0).r 1).r 3).l 1).l 3).r 4).l 0).l 3).r 4).l 1).l 0).r 2).r 4).l 2).r 0).r 1).l 2).l 3).r 4).r 0).r 1).l 2).r 4).r 0).r 1).r 3).l 3).l 0).r 1).r 1).l 3).r 4).l 3).l 2).r 0).r 4).r 2).l 1).r 1).l 0).r 4).r 2).l 0).r 4).l 1).r 3).ok := by
  apply Job.checked _ 0 0x5
  decide +kernel

theorem check_llllllrrrllrllrllrrlrrllrrrlrrrrllrrlrllrrrlrlrrlrl : ((((((((((((((((((((((((((((((((((((((((((((((((((((curveJob false).l 0).l 2).l 1).l 2).l 0).l 1).r 0).r 1).r 3).l 1).l 3).r 4).l 0).l 3).r 4).l 1).l 0).r 2).r 4).l 2).r 0).r 1).l 2).l 3).r 4).r 0).r 1).l 2).r 4).r 0).r 1).r 3).l 3).l 0).r 1).r 1).l 3).r 4).l 3).l 2).r 0).r 4).r 2).l 1).r 1).l 0).r 4).r 2).l 0).r 4).l 1).ok :=
  Job.join _ 3 check_llllllrrrllrllrllrrlrrllrrrlrrrrllrrlrllrrrlrlrrlrll check_llllllrrrllrllrllrrlrrllrrrlrrrrllrrlrllrrrlrlrrlrlr

theorem check_llllllrrrllrllrllrrlrrllrrrlrrrrllrrlrllrrrlrlrrlrrll : ((((((((((((((((((((((((((((((((((((((((((((((((((((((curveJob false).l 0).l 2).l 1).l 2).l 0).l 1).r 0).r 1).r 3).l 1).l 3).r 4).l 0).l 3).r 4).l 1).l 0).r 2).r 4).l 2).r 0).r 1).l 2).l 3).r 4).r 0).r 1).l 2).r 4).r 0).r 1).r 3).l 3).l 0).r 1).r 1).l 3).r 4).l 3).l 2).r 0).r 4).r 2).l 1).r 1).l 0).r 4).r 2).l 0).r 4).r 1).l 3).l 2).ok := by
  apply Job.checked _ 2 0x94a480
  decide +kernel

theorem check_llllllrrrllrllrllrrlrrllrrrlrrrrllrrlrllrrrlrlrrlrrlrl : (((((((((((((((((((((((((((((((((((((((((((((((((((((((curveJob false).l 0).l 2).l 1).l 2).l 0).l 1).r 0).r 1).r 3).l 1).l 3).r 4).l 0).l 3).r 4).l 1).l 0).r 2).r 4).l 2).r 0).r 1).l 2).l 3).r 4).r 0).r 1).l 2).r 4).r 0).r 1).r 3).l 3).l 0).r 1).r 1).l 3).r 4).l 3).l 2).r 0).r 4).r 2).l 1).r 1).l 0).r 4).r 2).l 0).r 4).r 1).l 3).r 2).l 0).ok := by
  apply Job.checked _ 9 0x6300c43188031806218c4004c621806310c0090c621806310c0098c031801200c60188631006300c6010c601880098c4300c621801218c4300c6218013180630024004c600cc609886304c4098c0310c601881018c0310c6218c100404
  decide +kernel

theorem check_llllllrrrllrllrllrrlrrllrrrlrrrrllrrlrllrrrlrlrrlrrlrrl : ((((((((((((((((((((((((((((((((((((((((((((((((((((((((curveJob false).l 0).l 2).l 1).l 2).l 0).l 1).r 0).r 1).r 3).l 1).l 3).r 4).l 0).l 3).r 4).l 1).l 0).r 2).r 4).l 2).r 0).r 1).l 2).l 3).r 4).r 0).r 1).l 2).r 4).r 0).r 1).r 3).l 3).l 0).r 1).r 1).l 3).r 4).l 3).l 2).r 0).r 4).r 2).l 1).r 1).l 0).r 4).r 2).l 0).r 4).r 1).l 3).r 2).r 0).l 3).ok := by
  apply Job.checked _ 2 0x6300c4
  decide +kernel

theorem check_llllllrrrllrllrllrrlrrllrrrlrrrrllrrlrllrrrlrlrrlrrlrrrl : (((((((((((((((((((((((((((((((((((((((((((((((((((((((((curveJob false).l 0).l 2).l 1).l 2).l 0).l 1).r 0).r 1).r 3).l 1).l 3).r 4).l 0).l 3).r 4).l 1).l 0).r 2).r 4).l 2).r 0).r 1).l 2).l 3).r 4).r 0).r 1).l 2).r 4).r 0).r 1).r 3).l 3).l 0).r 1).r 1).l 3).r 4).l 3).l 2).r 0).r 4).r 2).l 1).r 1).l 0).r 4).r 2).l 0).r 4).r 1).l 3).r 2).r 0).r 3).l 4).ok := by
  apply Job.checked _ 7 0x18c0310c601881318263042031886018c43002431886018c430026300c60048031806218c031026304c620406310c03188600486310c031886004c6018c009001
  decide +kernel

theorem check_llllllrrrllrllrllrrlrrllrrrlrrrrllrrlrllrrrlrlrrlrrlrrrr : (((((((((((((((((((((((((((((((((((((((((((((((((((((((((curveJob false).l 0).l 2).l 1).l 2).l 0).l 1).r 0).r 1).r 3).l 1).l 3).r 4).l 0).l 3).r 4).l 1).l 0).r 2).r 4).l 2).r 0).r 1).l 2).l 3).r 4).r 0).r 1).l 2).r 4).r 0).r 1).r 3).l 3).l 0).r 1).r 1).l 3).r 4).l 3).l 2).r 0).r 4).r 2).l 1).r 1).l 0).r 4).r 2).l 0).r 4).r 1).l 3).r 2).r 0).r 3).r 4).ok := by
  apply Job.checked _ 13 0x210142021420243180630406300c43180620406304c6080c6098c100086310c6200c601886310013180630024018c43188131806218c0310203188631006310c62002431806218c4018c0310c620026300c62180120022318034a40231826218c131026304c43182620406310c6204c609886300c40040431806218c431880098c43180620406300c431806204c6218c4080c609886300c40002630066300c431806204c6098c1080804202840486310c6204c6098c1098c131821000c6218c4018c431880090c60188631006304c431880098c4300c621801200c6218c4098c1318243180630081018c4318803188631001218c1310c6200c6018863100131886018c430024004494a401118c031068404c6018c0098c600486300c6004c609006300c6004c6018c0090c6018c0098c1200224a520088c608c86300c431806204c6218c4080c609886300c4000c601886300c4098c431881018c1310c601880004c60188331806218c031026310c60188101001
  decide +kernel

theorem check_llllllrrrllrllrllrrlrrllrrrlrrrrllrrlrllrrrlrlrrlrrlrrr : ((((((((((((((((((((((((((((((((((((((((((((((((((((((((curveJob false).l 0).l 2).l 1).l 2).l 0).l 1).r 0).r 1).r 3).l 1).l 3).r 4).l 0).l 3).r 4).l 1).l 0).r 2).r 4).l 2).r 0).r 1).l 2).l 3).r 4).r 0).r 1).l 2).r 4).r 0).r 1).r 3).l 3).l 0).r 1).r 1).l 3).r 4).l 3).l 2).r 0).r 4).r 2).l 1).r 1).l 0).r 4).r 2).l 0).r 4).r 1).l 3).r 2).r 0).r 3).ok :=
  Job.join _ 4 check_llllllrrrllrllrllrrlrrllrrrlrrrrllrrlrllrrrlrlrrlrrlrrrl check_llllllrrrllrllrllrrlrrllrrrlrrrrllrrlrllrrrlrlrrlrrlrrrr

theorem check_llllllrrrllrllrllrrlrrllrrrlrrrrllrrlrllrrrlrlrrlrrlrr : (((((((((((((((((((((((((((((((((((((((((((((((((((((((curveJob false).l 0).l 2).l 1).l 2).l 0).l 1).r 0).r 1).r 3).l 1).l 3).r 4).l 0).l 3).r 4).l 1).l 0).r 2).r 4).l 2).r 0).r 1).l 2).l 3).r 4).r 0).r 1).l 2).r 4).r 0).r 1).r 3).l 3).l 0).r 1).r 1).l 3).r 4).l 3).l 2).r 0).r 4).r 2).l 1).r 1).l 0).r 4).r 2).l 0).r 4).r 1).l 3).r 2).r 0).ok :=
  Job.join _ 3 check_llllllrrrllrllrllrrlrrllrrrlrrrrllrrlrllrrrlrlrrlrrlrrl check_llllllrrrllrllrllrrlrrllrrrlrrrrllrrlrllrrrlrlrrlrrlrrr

theorem check_llllllrrrllrllrllrrlrrllrrrlrrrrllrrlrllrrrlrlrrlrrlr : ((((((((((((((((((((((((((((((((((((((((((((((((((((((curveJob false).l 0).l 2).l 1).l 2).l 0).l 1).r 0).r 1).r 3).l 1).l 3).r 4).l 0).l 3).r 4).l 1).l 0).r 2).r 4).l 2).r 0).r 1).l 2).l 3).r 4).r 0).r 1).l 2).r 4).r 0).r 1).r 3).l 3).l 0).r 1).r 1).l 3).r 4).l 3).l 2).r 0).r 4).r 2).l 1).r 1).l 0).r 4).r 2).l 0).r 4).r 1).l 3).r 2).ok :=
  Job.join _ 0 check_llllllrrrllrllrllrrlrrllrrrlrrrrllrrlrllrrrlrlrrlrrlrl check_llllllrrrllrllrllrrlrrllrrrlrrrrllrrlrllrrrlrlrrlrrlrr

theorem check_llllllrrrllrllrllrrlrrllrrrlrrrrllrrlrllrrrlrlrrlrrl : (((((((((((((((((((((((((((((((((((((((((((((((((((((curveJob false).l 0).l 2).l 1).l 2).l 0).l 1).r 0).r 1).r 3).l 1).l 3).r 4).l 0).l 3).r 4).l 1).l 0).r 2).r 4).l 2).r 0).r 1).l 2).l 3).r 4).r 0).r 1).l 2).r 4).r 0).r 1).r 3).l 3).l 0).r 1).r 1).l 3).r 4).l 3).l 2).r 0).r 4).r 2).l 1).r 1).l 0).r 4).r 2).l 0).r 4).r 1).l 3).ok :=
  Job.join _ 2 check_llllllrrrllrllrllrrlrrllrrrlrrrrllrrlrllrrrlrlrrlrrll check_llllllrrrllrllrllrrlrrllrrrlrrrrllrrlrllrrrlrlrrlrrlr

theorem check_llllllrrrllrllrllrrlrrllrrrlrrrrllrrlrllrrrlrlrrlrrr : (((((((((((((((((((((((((((((((((((((((((((((((((((((curveJob false).l 0).l 2).l 1).l 2).l 0).l 1).r 0).r 1).r 3).l 1).l 3).r 4).l 0).l 3).r 4).l 1).l 0).r 2).r 4).l 2).r 0).r 1).l 2).l 3).r 4).r 0).r 1).l 2).r 4).r 0).r 1).r 3).l 3).l 0).r 1).r 1).l 3).r 4).l 3).l 2).r 0).r 4).r 2).l 1).r 1).l 0).r 4).r 2).l 0).r 4).r 1).r 3).ok := by
  apply Job.checked _ 0 0x5
  decide +kernel

theorem check_llllllrrrllrllrllrrlrrllrrrlrrrrllrrlrllrrrlrlrrlrr : ((((((((((((((((((((((((((((((((((((((((((((((((((((curveJob false).l 0).l 2).l 1).l 2).l 0).l 1).r 0).r 1).r 3).l 1).l 3).r 4).l 0).l 3).r 4).l 1).l 0).r 2).r 4).l 2).r 0).r 1).l 2).l 3).r 4).r 0).r 1).l 2).r 4).r 0).r 1).r 3).l 3).l 0).r 1).r 1).l 3).r 4).l 3).l 2).r 0).r 4).r 2).l 1).r 1).l 0).r 4).r 2).l 0).r 4).r 1).ok :=
  Job.join _ 3 check_llllllrrrllrllrllrrlrrllrrrlrrrrllrrlrllrrrlrlrrlrrl check_llllllrrrllrllrllrrlrrllrrrlrrrrllrrlrllrrrlrlrrlrrr

theorem check_llllllrrrllrllrllrrlrrllrrrlrrrrllrrlrllrrrlrlrrlr : (((((((((((((((((((((((((((((((((((((((((((((((((((curveJob false).l 0).l 2).l 1).l 2).l 0).l 1).r 0).r 1).r 3).l 1).l 3).r 4).l 0).l 3).r 4).l 1).l 0).r 2).r 4).l 2).r 0).r 1).l 2).l 3).r 4).r 0).r 1).l 2).r 4).r 0).r 1).r 3).l 3).l 0).r 1).r 1).l 3).r 4).l 3).l 2).r 0).r 4).r 2).l 1).r 1).l 0).r 4).r 2).l 0).r 4).ok :=
  Job.join _ 1 check_llllllrrrllrllrllrrlrrllrrrlrrrrllrrlrllrrrlrlrrlrl check_llllllrrrllrllrllrrlrrllrrrlrrrrllrrlrllrrrlrlrrlrr

theorem check_llllllrrrllrllrllrrlrrllrrrlrrrrllrrlrllrrrlrlrrl : ((((((((((((((((((((((((((((((((((((((((((((((((((curveJob false).l 0).l 2).l 1).l 2).l 0).l 1).r 0).r 1).r 3).l 1).l 3).r 4).l 0).l 3).r 4).l 1).l 0).r 2).r 4).l 2).r 0).r 1).l 2).l 3).r 4).r 0).r 1).l 2).r 4).r 0).r 1).r 3).l 3).l 0).r 1).r 1).l 3).r 4).l 3).l 2).r 0).r 4).r 2).l 1).r 1).l 0).r 4).r 2).l 0).ok :=
  Job.join _ 4 check_llllllrrrllrllrllrrlrrllrrrlrrrrllrrlrllrrrlrlrrll check_llllllrrrllrllrllrrlrrllrrrlrrrrllrrlrllrrrlrlrrlr

theorem check_llllllrrrllrllrllrrlrrllrrrlrrrrllrrlrllrrrlrlrrrl : (((((((((((((((((((((((((((((((((((((((((((((((((((curveJob false).l 0).l 2).l 1).l 2).l 0).l 1).r 0).r 1).r 3).l 1).l 3).r 4).l 0).l 3).r 4).l 1).l 0).r 2).r 4).l 2).r 0).r 1).l 2).l 3).r 4).r 0).r 1).l 2).r 4).r 0).r 1).r 3).l 3).l 0).r 1).r 1).l 3).r 4).l 3).l 2).r 0).r 4).r 2).l 1).r 1).l 0).r 4).r 2).r 0).l 4).ok := by
  apply Job.checked _ 9 0x18c4318813188631026300c43188631001000c6218c4098c0310c601881010c6018c0098c0218c1310c601880018c1310c60988031826218c131000098c0310c60188031806218c131001200c6218c4098c4318813188631026310c620400018c6080c6090c601886300c408086300c4318863100131806218c0310203188631026310c620406310c6204c6218c40800131806218c031006300c431806200240052948402
  decide +kernel

theorem check_llllllrrrllrllrllrrlrrllrrrlrrrrllrrlrllrrrlrlrrrrl : ((((((((((((((((((((((((((((((((((((((((((((((((((((curveJob false).l 0).l 2).l 1).l 2).l 0).l 1).r 0).r 1).r 3).l 1).l 3).r 4).l 0).l 3).r 4).l 1).l 0).r 2).r 4).l 2).r 0).r 1).l 2).l 3).r 4).r 0).r 1).l 2).r 4).r 0).r 1).r 3).l 3).l 0).r 1).r 1).l 3).r 4).l 3).l 2).r 0).r 4).r 2).l 1).r 1).l 0).r 4).r 2).r 0).r 4).l 2).ok := by
  apply Job.checked _ 2 0x94a420
  decide +kernel

theorem check_llllllrrrllrllrllrrlrrllrrrlrrrrllrrlrllrrrlrlrrrrrll : ((((((((((((((((((((((((((((((((((((((((((((((((((((((curveJob false).l 0).l 2).l 1).l 2).l 0).l 1).r 0).r 1).r 3).l 1).l 3).r 4).l 0).l 3).r 4).l 1).l 0).r 2).r 4).l 2).r 0).r 1).l 2).l 3).r 4).r 0).r 1).l 2).r 4).r 0).r 1).r 3).l 3).l 0).r 1).r 1).l 3).r 4).l 3).l 2).r 0).r 4).r 2).l 1).r 1).l 0).r 4).r 2).r 0).r 4).r 2).l 0).l 1).ok := by
  apply Job.checked _ 15 0x6310c6098c601080318c0218c6010c630081004a6310c6204c6218c4098c4318813188631824004004200840486304c6090c6098c1204c6098c1018c031801218c131820318063002408046304644a524008c6218c4098c4318c0204c6098c60108631804318c02042002100410c6098c1218c131824098c13188631020318063002431826310c620406300c60048100929088c608c8130c60298c4318813188630086310c60102031826218c131026304c43182620406300c43180431826218c131001000c3194c6218c601026310c6010c6218c020406304c6204c6098c4080c6098c4098c131821000c6098c1018c1318200100618c24
  decide +kernel

theorem check_llllllrrrllrllrllrrlrrllrrrlrrrrllrrlrllrrrlrlrrrrrlr : ((((((((((((((((((((((((((((((((((((((((((((((((((((((curveJob false).l 0).l 2).l 1).l 2).l 0).l 1).r 0).r 1).r 3).l 1).l 3).r 4).l 0).l 3).r 4).l 1).l 0).r 2).r 4).l 2).r 0).r 1).l 2).l 3).r 4).r 0).r 1).l 2).r 4).r 0).r 1).r 3).l 3).l 0).r 1).r 1).l 3).r 4).l 3).l 2).r 0).r 4).r 2).l 1).r 1).l 0).r 4).r 2).r 0).r 4).r 2).l 0).r 1).ok := by
  apply Job.checked _ 12 0x18c4318813188631026310c620420298c4318813188631026310c6204c6218c40840031826310c620406310c60988031806218c03102101129208c3194c6218c4098c4318813188631026310c620420018c6010c6218c4080c6218c4098c431881018c4318813188631021000894904618c203188631026310c6204c6218c408006300c43180431806218c0204c60188630086300c43180408006310c6204c6218c4018c431804080c60188630086300c431804098c0310c6010c6018863008100024
  decide +kernel

theorem check_llllllrrrllrllrllrrlrrllrrrlrrrrllrrlrllrrrlrlrrrrrl : (((((((((((((((((((((((((((((((((((((((((((((((((((((curveJob false).l 0).l 2).l 1).l 2).l 0).l 1).r 0).r 1).r 3).l 1).l 3).r 4).l 0).l 3).r 4).l 1).l 0).r 2).r 4).l 2).r 0).r 1).l 2).l 3).r 4).r 0).r 1).l 2).r 4).r 0).r 1).r 3).l 3).l 0).r 1).r 1).l 3).r 4).l 3).l 2).r 0).r 4).r 2).l 1).r 1).l 0).r 4).r 2).r 0).r 4).r 2).l 0).ok :=
  Job.join _ 1 check_llllllrrrllrllrllrrlrrllrrrlrrrrllrrlrllrrrlrlrrrrrll check_llllllrrrllrllrllrrlrrllrrrlrrrrllrrlrllrrrlrlrrrrrlr

theorem check_llllllrrrllrllrllrrlrrllrrrlrrrrllrrlrllrrrlrlrrrrrr : (((((((((((((((((((((((((((((((((((((((((((((((((((((curveJob false).l 0).l 2).l 1).l 2).l 0).l 1).r 0).r 1).r 3).l 1).l 3).r 4).l 0).l 3).r 4).l 1).l 0).r 2).r 4).l 2).r 0).r 1).l 2).l 3).r 4).r 0).r 1).l 2).r 4).r 0).r 1).r 3).l 3).l 0).r 1).r 1).l 3).r 4).l 3).l 2).r 0).r 4).r 2).l 1).r 1).l 0).r 4).r 2).r 0).r 4).r 2).r 0).ok := by
  apply Job.checked _ 6 0x6304c6218c4080c630086304c6080c6218c40800431826310c620406310c6204c6098c1018c43188100081
  decide +kernel

theorem check_llllllrrrllrllrllrrlrrllrrrlrrrrllrrlrllrrrlrlrrrrr : ((((((((((((((((((((((((((((((((((((((((((((((((((((curveJob false).l 0).l 2).l 1).l 2).l 0).l 1).r 0).r 1).r 3).l 1).l 3).r 4).l 0).l 3).r 4).l 1).l 0).r 2).r 4).l 2).r 0).r 1).l 2).l 3).r 4).r 0).r 1).l 2).r 4).r 0).r 1).r 3).l 3).l 0).r 1).r 1).l 3).r 4).l 3).l 2).r 0).r 4).r 2).l 1).r 1).l 0).r 4).r 2).r 0).r 4).r 2).ok :=
  Job.join _ 0 check_llllllrrrllrllrllrrlrrllrrrlrrrrllrrlrllrrrlrlrrrrrl check_llllllrrrllrllrllrrlrrllrrrlrrrrllrrlrllrrrlrlrrrrrr

theorem check_llllllrrrllrllrllrrlrrllrrrlrrrrllrrlrllrrrlrlrrrr : (((((((((((((((((((((((((((((((((((((((((((((((((((curveJob false).l 0).l 2).l 1).l 2).l 0).l 1).r 0).r 1).r 3).l 1).l 3).r 4).l 0).l 3).r 4).l 1).l 0).r 2).r 4).l 2).r 0).r 1).l 2).l 3).r 4).r 0).r 1).l 2).r 4).r 0).r 1).r 3).l 3).l 0).r 1).r 1).l 3).r 4).l 3).l 2).r 0).r 4).r 2).l 1).r 1).l 0).r 4).r 2).r 0).r 4).ok :=
  Job.join _ 2 check_llllllrrrllrllrllrrlrrllrrrlrrrrllrrlrllrrrlrlrrrrl check_llllllrrrllrllrllrrlrrllrrrlrrrrllrrlrllrrrlrlrrrrr

theorem check_llllllrrrllrllrllrrlrrllrrrlrrrrllrrlrllrrrlrlrrr : ((((((((((((((((((((((((((((((((((((((((((((((((((curveJob false).l 0).l 2).l 1).l 2).l 0).l 1).r 0).r 1).r 3).l 1).l 3).r 4).l 0).l 3).r 4).l 1).l 0).r 2).r 4).l 2).r 0).r 1).l 2).l 3).r 4).r 0).r 1).l 2).r 4).r 0).r 1).r 3).l 3).l 0).r 1).r 1).l 3).r 4).l 3).l 2).r 0).r 4).r 2).l 1).r 1).l 0).r 4).r 2).r 0).ok :=
  Job.join _ 4 check_llllllrrrllrllrllrrlrrllrrrlrrrrllrrlrllrrrlrlrrrl check_llllllrrrllrllrllrrlrrllrrrlrrrrllrrlrllrrrlrlrrrr

theorem check_llllllrrrllrllrllrrlrrllrrrlrrrrllrrlrllrrrlrlrr : (((((((((((((((((((((((((((((((((((((((((((((((((curveJob false).l 0).l 2).l 1).l 2).l 0).l 1).r 0).r 1).r 3).l 1).l 3).r 4).l 0).l 3).r 4).l 1).l 0).r 2).r 4).l 2).r 0).r 1).l 2).l 3).r 4).r 0).r 1).l 2).r 4).r 0).r 1).r 3).l 3).l 0).r 1).r 1).l 3).r 4).l 3).l 2).r 0).r 4).r 2).l 1).r 1).l 0).r 4).r 2).ok :=
  Job.join _ 0 check_llllllrrrllrllrllrrlrrllrrrlrrrrllrrlrllrrrlrlrrl check_llllllrrrllrllrllrrlrrllrrrlrrrrllrrlrllrrrlrlrrr

theorem check_llllllrrrllrllrllrrlrrllrrrlrrrrllrrlrllrrrlrlr : ((((((((((((((((((((((((((((((((((((((((((((((((curveJob false).l 0).l 2).l 1).l 2).l 0).l 1).r 0).r 1).r 3).l 1).l 3).r 4).l 0).l 3).r 4).l 1).l 0).r 2).r 4).l 2).r 0).r 1).l 2).l 3).r 4).r 0).r 1).l 2).r 4).r 0).r 1).r 3).l 3).l 0).r 1).r 1).l 3).r 4).l 3).l 2).r 0).r 4).r 2).l 1).r 1).l 0).r 4).ok :=
  Job.join _ 2 check_llllllrrrllrllrllrrlrrllrrrlrrrrllrrlrllrrrlrlrl check_llllllrrrllrllrllrrlrrllrrrlrrrrllrrlrllrrrlrlrr

theorem check_llllllrrrllrllrllrrlrrllrrrlrrrrllrrlrllrrrlrl : (((((((((((((((((((((((((((((((((((((((((((((((curveJob false).l 0).l 2).l 1).l 2).l 0).l 1).r 0).r 1).r 3).l 1).l 3).r 4).l 0).l 3).r 4).l 1).l 0).r 2).r 4).l 2).r 0).r 1).l 2).l 3).r 4).r 0).r 1).l 2).r 4).r 0).r 1).r 3).l 3).l 0).r 1).r 1).l 3).r 4).l 3).l 2).r 0).r 4).r 2).l 1).r 1).l 0).ok :=
  Job.join _ 4 check_llllllrrrllrllrllrrlrrllrrrlrrrrllrrlrllrrrlrll check_llllllrrrllrllrllrrlrrllrrrlrrrrllrrlrllrrrlrlr

theorem check_llllllrrrllrllrllrrlrrllrrrlrrrrllrrlrllrrrlrr : (((((((((((((((((((((((((((((((((((((((((((((((curveJob false).l 0).l 2).l 1).l 2).l 0).l 1).r 0).r 1).r 3).l 1).l 3).r 4).l 0).l 3).r 4).l 1).l 0).r 2).r 4).l 2).r 0).r 1).l 2).l 3).r 4).r 0).r 1).l 2).r 4).r 0).r 1).r 3).l 3).l 0).r 1).r 1).l 3).r 4).l 3).l 2).r 0).r 4).r 2).l 1).r 1).r 0).ok := by
  apply Job.checked _ 11 0x18c6080c6304043180630406304c6084c6218c601020018c4318813188631026310c6204c6218c60102100080318c601009484c6218c408086300c6010c6098c1204c6218c4098c0310c601881018c131886310203180630024080c6024c0218c03180401926004c6090c6098c1200244a48201122
  decide +kernel

theorem check_llllllrrrllrllrllrrlrrllrrrlrrrrllrrlrllrrrlr : ((((((((((((((((((((((((((((((((((((((((((((((curveJob false).l 0).l 2).l 1).l 2).l 0).l 1).r 0).r 1).r 3).l 1).l 3).r 4).l 0).l 3).r 4).l 1).l 0).r 2).r 4).l 2).r 0).r 1).l 2).l 3).r 4).r 0).r 1).l 2).r 4).r 0).r 1).r 3).l 3).l 0).r 1).r 1).l 3).r 4).l 3).l 2).r 0).r 4).r 2).l 1).r 1).ok :=
  Job.join _ 0 check_llllllrrrllrllrllrrlrrllrrrlrrrrllrrlrllrrrlrl check_llllllrrrllrllrllrrlrrllrrrlrrrrllrrlrllrrrlrr

theorem check_llllllrrrllrllrllrrlrrllrrrlrrrrllrrlrllrrrl : (((((((((((((((((((((((((((((((((((((((((((((curveJob false).l 0).l 2).l 1).l 2).l 0).l 1).r 0).r 1).r 3).l 1).l 3).r 4).l 0).l 3).r 4).l 1).l 0).r 2).r 4).l 2).r 0).r 1).l 2).l 3).r 4).r 0).r 1).l 2).r 4).r 0).r 1).r 3).l 3).l 0).r 1).r 1).l 3).r 4).l 3).l 2).r 0).r 4).r 2).l 1).ok :=
  Job.join _ 1 check_llllllrrrllrllrllrrlrrllrrrlrrrrllrrlrllrrrll check_llllllrrrllrllrllrrlrrllrrrlrrrrllrrlrllrrrlr

theorem check_llllllrrrllrllrllrrlrrllrrrlrrrrllrrlrllrrrrll : (((((((((((((((((((((((((((((((((((((((((((((((curveJob false).l 0).l 2).l 1).l 2).l 0).l 1).r 0).r 1).r 3).l 1).l 3).r 4).l 0).l 3).r 4).l 1).l 0).r 2).r 4).l 2).r 0).r 1).l 2).l 3).r 4).r 0).r 1).l 2).r 4).r 0).r 1).r 3).l 3).l 0).r 1).r 1).l 3).r 4).l 3).l 2).r 0).r 4).r 2).r 1).l 0).l 4).ok := by
  apply Job.checked _ 11 0x6300c6004c6018c0090c6018c0098c031801200c6018c0098c031801218c031801318063002400529008c601886300c4098c0310c601881010c609886300c4018c031006300c431806204c6218c408026310c6200c60188631001200c6098c1018c031801218c0318013180630024018c131820318c0080c6018c0090c6018c0098c0318012002948046300c431806200c6098c1018c13182000486300c6004c6090c6098c0200c601886300c4098c431881004c60988631006300c431880090014a402
  decide +kernel

theorem check_llllllrrrllrllrllrrlrrllrrrlrrrrllrrlrllrrrrlrl : ((((((((((((((((((((((((((((((((((((((((((((((((curveJob false).l 0).l 2).l 1).l 2).l 0).l 1).r 0).r 1).r 3).l 1).l 3).r 4).l 0).l 3).r 4).l 1).l 0).r 2).r 4).l 2).r 0).r 1).l 2).l 3).r 4).r 0).r 1).l 2).r 4).r 0).r 1).r 3).l 3).l 0).r 1).r 1).l 3).r 4).l 3).l 2).r 0).r 4).r 2).r 1).l 0).r 4).l 2).ok := by
  apply Job.checked _ 1 0x2520
  decide +kernel

theorem check_llllllrrrllrllrllrrlrrllrrrlrrrrllrrlrllrrrrlrrlll : (((((((((((((((((((((((((((((((((((((((((((((((((((curveJob false).l 0).l 2).l 1).l 2).l 0).l 1).r 0).r 1).r 3).l 1).l 3).r 4).l 0).l 3).r 4).l 1).l 0).r 2).r 4).l 2).r 0).r 1).l 2).l 3).r 4).r 0).r 1).l 2).r 4).r 0).r 1).r 3).l 3).l 0).r 1).r 1).l 3).r 4).l 3).l 2).r 0).r 4).r 2).r 1).l 0).r 4).r 2).l 1).l 0).l 4).ok := by
  apply Job.checked _ 10 0x14c6098c1218c031006304c6090c601880098c4318803188631001218c43188031886310013180630024018c01a52010ca6310c431886204c601886218c0310c4084c60188630086300c431804080c609886304c4098c0310c60188100061
  decide +kernel

theorem check_llllllrrrllrllrllrrlrrllrrrlrrrrllrrlrllrrrrlrrllrlll : ((((((((((((((((((((((((((((((((((((((((((((((((((((((curveJob false).l 0).l 2).l 1).l 2).l 0).l 1).r 0).r 1).r 3).l 1).l 3).r 4).l 0).l 3).r 4).l 1).l 0).r 2).r 4).l 2).r 0).r 1).l 2).l 3).r 4).r 0).r 1).l 2).r 4).r 0).r 1).r 3).l 3).l 0).r 1).r 1).l 3).r 4).l 3).l 2).r 0).r 4).r 2).r 1).l 0).r 4).r 2).l 1).l 0).r 4).l 1).l 3).l 2).ok := by
  apply Job.checked _ 1 0x2520
  decide +kernel

theorem check_llllllrrrllrllrllrrlrrllrrrlrrrrllrrlrllrrrrlrrllrllrl : (((((((((((((((((((((((((((((((((((((((((((((((((((((((curveJob false).l 0).l 2).l 1).l 2).l 0).l 1).r 0).r 1).r 3).l 1).l 3).r 4).l 0).l 3).r 4).l 1).l 0).r 2).r 4).l 2).r 0).r 1).l 2).l 3).r 4).r 0).r 1).l 2).r 4).r 0).r 1).r 3).l 3).l 0).r 1).r 1).l 3).r 4).l 3).l 2).r 0).r 4).r 2).r 1).l 0).r 4).r 2).l 1).l 0).r 4).l 1).l 3).r 2).l 0).ok := by
  apply Job.checked _ 9 0x18c0310c601881318263040031806310c0090c6018c430026300c60048031806218c4018c0310c620026310c03188600486310c031886004c6018c0090014184331826218c131026300c43180620406300c43180620404
  decide +kernel

theorem check_llllllrrrllrllrllrrlrrllrrrlrrrrllrrlrllrrrrlrrllrllrr : (((((((((((((((((((((((((((((((((((((((((((((((((((((((curveJob false).l 0).l 2).l 1).l 2).l 0).l 1).r 0).r 1).r 3).l 1).l 3).r 4).l 0).l 3).r 4).l 1).l 0).r 2).r 4).l 2).r 0).r 1).l 2).l 3).r 4).r 0).r 1).l 2).r 4).r 0).r 1).r 3).l 3).l 0).r 1).r 1).l 3).r 4).l 3).l 2).r 0).r 4).r 2).r 1).l 0).r 4).r 2).l 1).l 0).r 4).l 1).l 3).r 2).r 0).ok := by
  apply Job.checked _ 15 0x19014200820108081080a02442008404080210120529225240a4c03112601881018c131820318203180630024018c43188131806218c431020318263040631801018c031801200223182331806218c031026300c43180620406310c6080c6218c4084044a48231826218c031006300c43180620426310c6204c6218c408406300c431806204c6098c1000804208822101410284010041026318203182431886218c0310c4080c6098c1098c131820018c031801200c6018c1018c0310c601881018c1318203182630400218c431880318863100131806300240044630066300c431806204c601886300c4080c6218c4098c431881080894a400118c0310c60188131806218c0310213188631026310c62042031806218c031026304c608404004c609886310c4098c0310c601881018c031801318c009006300c431806204c6018c1080c6098c1010c621806310c0098c0318012002431883
  decide +kernel

theorem check_llllllrrrllrllrllrrlrrllrrrlrrrrllrrlrllrrrrlrrllrllr : ((((((((((((((((((((((((((((((((((((((((((((((((((((((curveJob false).l 0).l 2).l 1).l 2).l 0).l 1).r 0).r 1).r 3).l 1).l 3).r 4).l 0).l 3).r 4).l 1).l 0).r 2).r 4).l 2).r 0).r 1).l 2).l 3).r 4).r 0).r 1).l 2).r 4).r 0).r 1).r 3).l 3).l 0).r 1).r 1).l 3).r 4).l 3).l 2).r 0).r 4).r 2).r 1).l 0).r 4).r 2).l 1).l 0).r 4).l 1).l 3).r 2).ok :=
  Job.join _ 0 check_llllllrrrllrllrllrrlrrllrrrlrrrrllrrlrllrrrrlrrllrllrl check_llllllrrrllrllrllrrlrrllrrrlrrrrllrrlrllrrrrlrrllrllrr

theorem check_llllllrrrllrllrllrrlrrllrrrlrrrrllrrlrllrrrrlrrllrll : (((((((((((((((((((((((((((((((((((((((((((((((((((((curveJob false).l 0).l 2).l 1).l 2).l 0).l 1).r 0).r 1).r 3).l 1).l 3).r 4).l 0).l 3).r 4).l 1).l 0).r 2).r 4).l 2).r 0).r 1).l 2).l 3).r 4).r 0).r 1).l 2).r 4).r 0).r 1).r 3).l 3).l 0).r 1).r 1).l 3).r 4).l 3).l 2).r 0).r 4).r 2).r 1).l 0).r 4).r 2).l 1).l 0).r 4).l 1).l 3).ok :=
  Job.join _ 2 check_llllllrrrllrllrllrrlrrllrrrlrrrrllrrlrllrrrrlrrllrlll check_llllllrrrllrllrllrrlrrllrrrlrrrrllrrlrllrrrrlrrllrllr

theorem check_llllllrrrllrllrllrrlrrllrrrlrrrrllrrlrllrrrrlrrllrlr : (((((((((((((((((((((((((((((((((((((((((((((((((((((curveJob false).l 0).l 2).l 1).l 2).l 0).l 1).r 0).r 1).r 3).l 1).l 3).r 4).l 0).l 3).r 4).l 1).l 0).r 2).r 4).l 2).r 0).r 1).l 2).l 3).r 4).r 0).r 1).l 2).r 4).r 0).r 1).r 3).l 3).l 0).r 1).r 1).l 3).r 4).l 3).l 2).r 0).r 4).r 2).r 1).l 0).r 4).r 2).l 1).l 0).r 4).l 1).r 3).ok := by
  apply Job.checked _ 0 0x5
  decide +kernel

theorem check_llllllrrrllrllrllrrlrrllrrrlrrrrllrrlrllrrrrlrrllrl : ((((((((((((((((((((((((((((((((((((((((((((((((((((curveJob false).l 0).l 2).l 1).l 2).l 0).l 1).r 0).r 1).r 3).l 1).l 3).r 4).l 0).l 3).r 4).l 1).l 0).r 2).r 4).l 2).r 0).r 1).l 2).l 3).r 4).r 0).r 1).l 2).r 4).r 0).r 1).r 3).l 3).l 0).r 1).r 1).l 3).r 4).l 3).l 2).r 0).r 4).r 2).r 1).l 0).r 4).r 2).l 1).l 0).r 4).l 1).ok :=
  Job.join _ 3 check_llllllrrrllrllrllrrlrrllrrrlrrrrllrrlrllrrrrlrrllrll check_llllllrrrllrllrllrrlrrllrrrlrrrrllrrlrllrrrrlrrllrlr

theorem check_llllllrrrllrllrllrrlrrllrrrlrrrrllrrlrllrrrrlrrllrr : ((((((((((((((((((((((((((((((((((((((((((((((((((((curveJob false).l 0).l 2).l 1).l 2).l 0).l 1).r 0).r 1).r 3).l 1).l 3).r 4).l 0).l 3).r 4).l 1).l 0).r 2).r 4).l 2).r 0).r 1).l 2).l 3).r 4).r 0).r 1).l 2).r 4).r 0).r 1).r 3).l 3).l 0).r 1).r 1).l 3).r 4).l 3).l 2).r 0).r 4).r 2).r 1).l 0).r 4).r 2).l 1).l 0).r 4).r 1).ok := by
  apply Job.checked _ 16 0x531826310c620406300c600486300c6004c609006304c6218c4080c6018c0090c6018c0098c03180120026300c6010c6098803180630086304c40048631069118c4310c6218813180621886300c43102131806218c0218c0310c601020018c13188631020318063002431886018c430026300c60048031826310c620406300c600486310c031886004c6018c00900130cc6218c4098c0310c601880098c0310c60188101129208c609886304c4098c0310c601881018c0310c601881018c13188131826304002252410026300c431806204c601886300c4080c6018c0098c1200c601886300c4098c0310c601881018c031801318240048631066304c6084c6098c1000c6018c0090c6018c0098c1200c6218c4098c131820018c031801218c03180131824004c6098c0218c031006304c6010c601880090c620c0948043
  decide +kernel

theorem check_llllllrrrllrllrllrrlrrllrrrlrrrrllrrlrllrrrrlrrllr : (((((((((((((((((((((((((((((((((((((((((((((((((((curveJob false).l 0).l 2).l 1).l 2).l 0).l 1).r 0).r 1).r 3).l 1).l 3).r 4).l 0).l 3).r 4).l 1).l 0).r 2).r 4).l 2).r 0).r 1).l 2).l 3).r 4).r 0).r 1).l 2).r 4).r 0).r 1).r 3).l 3).l 0).r 1).r 1).l 3).r 4).l 3).l 2).r 0).r 4).r 2).r 1).l 0).r 4).r 2).l 1).l 0).r 4).ok :=
  Job.join _ 1 check_llllllrrrllrllrllrrlrrllrrrlrrrrllrrlrllrrrrlrrllrl check_llllllrrrllrllrllrrlrrllrrrlrrrrllrrlrllrrrrlrrllrr

theorem check_llllllrrrllrllrllrrlrrllrrrlrrrrllrrlrllrrrrlrrll : ((((((((((((((((((((((((((((((((((((((((((((((((((curveJob false).l 0).l 2).l 1).l 2).l 0).l 1).r 0).r 1).r 3).l 1).l 3).r 4).l 0).l 3).r 4).l 1).l 0).r 2).r 4).l 2).r 0).r 1).l 2).l 3).r 4).r 0).r 1).l 2).r 4).r 0).r 1).r 3).l 3).l 0).r 1).r 1).l 3).r 4).l 3).l 2).r 0).r 4).r 2).r 1).l 0).r 4).r 2).l 1).l 0).ok :=
  Job.join _ 4 check_llllllrrrllrllrllrrlrrllrrrlrrrrllrrlrllrrrrlrrlll check_llllllrrrllrllrllrrlrrllrrrlrrrrllrrlrllrrrrlrrllr

theorem check_llllllrrrllrllrllrrlrrllrrrlrrrrllrrlrllrrrrlrrlrl : (((((((((((((((((((((((((((((((((((((((((((((((((((curveJob false).l 0).l 2).l 1).l 2).l 0).l 1).r 0).r 1).r 3).l 1).l 3).r 4).l 0).l 3).r 4).l 1).l 0).r 2).r 4).l 2).r 0).r 1).l 2).l 3).r 4).r 0).r 1).l 2).r 4).r 0).r 1).r 3).l 3).l 0).r 1).r 1).l 3).r 4).l 3).l 2).r 0).r 4).r 2).r 1).l 0).r 4).r 2).l 1).r 0).l 4).ok := by
  apply Job.checked _ 9 0x6300c6210c6018c4204c6098c4018c4218c431880318062102031806218c031006300c43180620006300c6004c6010c6018c0098c120026310c6200c6218c4004803180631026310c6204c6218c031020018c43188131806218c031020218c0318013180431806218c031000318063002630086300c4318062000131806218c4018c0310c601880090014a402
  decide +kernel

theorem check_llllllrrrllrllrllrrlrrllrrrlrrrrllrrlrllrrrrlrrlrr : (((((((((((((((((((((((((((((((((((((((((((((((((((curveJob false).l 0).l 2).l 1).l 2).l 0).l 1).r 0).r 1).r 3).l 1).l 3).r 4).l 0).l 3).r 4).l 1).l 0).r 2).r 4).l 2).r 0).r 1).l 2).l 3).r 4).r 0).r 1).l 2).r 4).r 0).r 1).r 3).l 3).l 0).r 1).r 1).l 3).r 4).l 3).l 2).r 0).r 4).r 2).r 1).l 0).r 4).r 2).l 1).r 0).r 4).ok := by
  apply Job.checked _ 16 0x6304c6218c4080c6098c13188631020010c6098c431881018c1318c0218c431881000813188631026310c6204c6218c408406310c6204c6098c1098c431881000c6218c4098c4318813188631020010a6310c6204c6018c608086300c630404080c6218c4098c6000c6010c63040630081010c620d03185290880631804318c0218c1200c601886300c4098c0310c601881000c6218c4098c0310c601881018c0310c62188131806218c13102000486310c6204c6218c4098c431881080a6310c6204c6018c608086300c630404080c6218c6090263182031804318c1018c0204043188340c653182630406310c6204c6300863180408006304c6098c1080c6218c4098c0310c6018810008818c29484403188631026300c43180620406310c4318062188131886218c0310c408006310c6204c6218c4098c431881000c60188630086300c431804098c0310c431806218c020400090204a402
  decide +kernel

theorem check_llllllrrrllrllrllrrlrrllrrrlrrrrllrrlrllrrrrlrrlr : ((((((((((((((((((((((((((((((((((((((((((((((((((curveJob false).l 0).l 2).l 1).l 2).l 0).l 1).r 0).r 1).r 3).l 1).l 3).r 4).l 0).l 3).r 4).l 1).l 0).r 2).r 4).l 2).r 0).r 1).l 2).l 3).r 4).r 0).r 1).l 2).r 4).r 0).r 1).r 3).l 3).l 0).r 1).r 1).l 3).r 4).l 3).l 2).r 0).r 4).r 2).r 1).l 0).r 4).r 2).l 1).r 0).ok :=
  Job.join _ 4 check_llllllrrrllrllrllrrlrrllrrrlrrrrllrrlrllrrrrlrrlrl check_llllllrrrllrllrllrrlrrllrrrlrrrrllrrlrllrrrrlrrlrr

theorem check_llllllrrrllrllrllrrlrrllrrrlrrrrllrrlrllrrrrlrrl : (((((((((((((((((((((((((((((((((((((((((((((((((curveJob false).l 0).l 2).l 1).l 2).l 0).l 1).r 0).r 1).r 3).l 1).l 3).r 4).l 0).l 3).r 4).l 1).l 0).r 2).r 4).l 2).r 0).r 1).l 2).l 3).r 4).r 0).r 1).l 2).r 4).r 0).r 1).r 3).l 3).l 0).r 1).r 1).l 3).r 4).l 3).l 2).r 0).r 4).r 2).r 1).l 0).r 4).r 2).l 1).ok :=
  Job.join _ 0 check_llllllrrrllrllrllrrlrrllrrrlrrrrllrrlrllrrrrlrrll check_llllllrrrllrllrllrrlrrllrrrlrrrrllrrlrllrrrrlrrlr

theorem check_llllllrrrllrllrllrrlrrllrrrlrrrrllrrlrllrrrrlrrrll : (((((((((((((((((((((((((((((((((((((((((((((((((((curveJob false).l 0).l 2).l 1).l 2).l 0).l 1).r 0).r 1).r 3).l 1).l 3).r 4).l 0).l 3).r 4).l 1).l 0).r 2).r 4).l 2).r 0).r 1).l 2).l 3).r 4).r 0).r 1).l 2).r 4).r 0).r 1).r 3).l 3).l 0).r 1).r 1).l 3).r 4).l 3).l 2).r 0).r 4).r 2).r 1).l 0).r 4).r 2).r 1).l 0).l 4).ok := by
  apply Job.checked _ 8 0x18c0310c6200c6018863100131886018c43002431806218c031026310c620400488c6218c1018c031006310c6204c601880098c4300c621801218c0310c60188131886300c40800948041
  decide +kernel

theorem check_llllllrrrllrllrllrrlrrllrrrlrrrrllrrlrllrrrrlrrrlrl : ((((((((((((((((((((((((((((((((((((((((((((((((((((curveJob false).l 0).l 2).l 1).l 2).l 0).l 1).r 0).r 1).r 3).l 1).l 3).r 4).l 0).l 3).r 4).l 1).l 0).r 2).r 4).l 2).r 0).r 1).l 2).l 3).r 4).r 0).r 1).l 2).r 4).r 0).r 1).r 3).l 3).l 0).r 1).r 1).l 3).r 4).l 3).l 2).r 0).r 4).r 2).r 1).l 0).r 4).r 2).r 1).l 0).r 4).l 2).ok := by
  apply Job.checked _ 2 0x94a401
  decide +kernel

theorem check_llllllrrrllrllrllrrlrrllrrrlrrrrllrrlrllrrrrlrrrlrrl : (((((((((((((((((((((((((((((((((((((((((((((((((((((curveJob false).l 0).l 2).l 1).l 2).l 0).l 1).r 0).r 1).r 3).l 1).l 3).r 4).l 0).l 3).r 4).l 1).l 0).r 2).r 4).l 2).r 0).r 1).l 2).l 3).r 4).r 0).r 1).l 2).r 4).r 0).r 1).r 3).l 3).l 0).r 1).r 1).l 3).r 4).l 3).l 2).r 0).r 4).r 2).r 1).l 0).r 4).r 2).r 1).l 0).r 4).r 2).l 1).ok := by
  apply Job.checked _ 15 0x53188631006310c620406300c6004c609006310c6200c6218c4080c6018c0098c120026300c43188031806218c031001218c4198c431820318863102131806218c03102031886018c4300240252011863298c13182031806300243180630026304803182631881018c031801218c03180131824004c6018c0218c131006300c6010c609880090c620cc6218c4098c431881098c0310c601881018c031821318263040020129008c3184c601886300c4098c431881018c0310c601881018c0310c60188131886300c4080c601886300c408024298c0310c60188131886300c4080c6018c0098c1200c6098c1098c131820018c031801218c03180131824004c6098c0218c031006304c6010c601880090c620c60
  decide +kernel

theorem check_llllllrrrllrllrllrrlrrllrrrlrrrrllrrlrllrrrrlrrrlrrr : (((((((((((((((((((((((((((((((((((((((((((((((((((((curveJob false).l 0).l 2).l 1).l 2).l 0).l 1).r 0).r 1).r 3).l 1).l 3).r 4).l 0).l 3).r 4).l 1).l 0).r 2).r 4).l 2).r 0).r 1).l 2).l 3).r 4).r 0).r 1).l 2).r 4).r 0).r 1).r 3).l 3).l 0).r 1).r 1).l 3).r 4).l 3).l 2).r 0).r 4).r 2).r 1).l 0).r 4).r 2).r 1).l 0).r 4).r 2).r 1).ok := by
  apply Job.checked _ 14 0x531886300c4018c431881018c6080c6010c63002630480098c0310c6200c60188631001218c4198c0310c6010c6018863008131826218c1310200206948043298c0310c60988031806300263008031806218c431880098c03180131824004c60188631006300c431880090c620cc601886300c4098c131881018c4300c62180120129008c3184c6218c031026310c620406304c43180620006300c431806204c6218c4080c609886300c400024298c0310c601881318863102031806300263008031806218c031026310c620406300c6004c60100131806218c4018c0310c601880090c620c60
  decide +kernel

theorem check_llllllrrrllrllrllrrlrrllrrrlrrrrllrrlrllrrrrlrrrlrr : ((((((((((((((((((((((((((((((((((((((((((((((((((((curveJob false).l 0).l 2).l 1).l 2).l 0).l 1).r 0).r 1).r 3).l 1).l 3).r 4).l 0).l 3).r 4).l 1).l 0).r 2).r 4).l 2).r 0).r 1).l 2).l 3).r 4).r 0).r 1).l 2).r 4).r 0).r 1).r 3).l 3).l 0).r 1).r 1).l 3).r 4).l 3).l 2).r 0).r 4).r 2).r 1).l 0).r 4).r 2).r 1).l 0).r 4).r 2).ok :=
  Job.join _ 1 check_llllllrrrllrllrllrrlrrllrrrlrrrrllrrlrllrrrrlrrrlrrl check_llllllrrrllrllrllrrlrrllrrrlrrrrllrrlrllrrrrlrrrlrrr

theorem check_llllllrrrllrllrllrrlrrllrrrlrrrrllrrlrllrrrrlrrrlr : (((((((((((((((((((((((((((((((((((((((((((((((((((curveJob false).l 0).l 2).l 1).l 2).l 0).l 1).r 0).r 1).r 3).l 1).l 3).r 4).l 0).l 3).r 4).l 1).l 0).r 2).r 4).l 2).r 0).r 1).l 2).l 3).r 4).r 0).r 1).l 2).r 4).r 0).r 1).r 3).l 3).l 0).r 1).r 1).l 3).r 4).l 3).l 2).r 0).r 4).r 2).r 1).l 0).r 4).r 2).r 1).l 0).r 4).ok :=
  Job.join _ 2 check_llllllrrrllrllrllrrlrrllrrrlrrrrllrrlrllrrrrlrrrlrl check_llllllrrrllrllrllrrlrrllrrrlrrrrllrrlrllrrrrlrrrlrr

theorem check_llllllrrrllrllrllrrlrrllrrrlrrrrllrrlrllrrrrlrrrl : ((((((((((((((((((((((((((((((((((((((((((((((((((curveJob false).l 0).l 2).l 1).l 2).l 0).l 1).r 0).r 1).r 3).l 1).l 3).r 4).l 0).l 3).r 4).l 1).l 0).r 2).r 4).l 2).r 0).r 1).l 2).l 3).r 4).r 0).r 1).l 2).r 4).r 0).r 1).r 3).l 3).l 0).r 1).r 1).l 3).r 4).l 3).l 2).r 0).r 4).r 2).r 1).l 0).r 4).r 2).r 1).l 0).ok :=
  Job.join _ 4 check_llllllrrrllrllrllrrlrrllrrrlrrrrllrrlrllrrrrlrrrll check_llllllrrrllrllrllrrlrrllrrrlrrrrllrrlrllrrrrlrrrlr

end StatePeaks.Proof.PlanarProof.NearRangeTree
