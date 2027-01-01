module

public import PeakReview.PlanarProof.CurveCheck

/-!
NearRange enclosure, leaves 28033 through 32533 of 45992.
Each natural literal stores five-bit instructions in preorder, low bits first.
A branch consumes both children. Each terminal requires its exact leaf check.
-/

@[expose] public section

namespace StatePeaks.Proof.PlanarProof.NearRangeTree
open StatePeaks.Proof.CorrectionProof

set_option maxHeartbeats 12000000
set_option maxRecDepth 16384

theorem check_llllllrrrllrllrrlllrlrrllrrlrrrrr : ((((((((((((((((((((((((((((((((((curveJob false).l 0).l 2).l 1).l 2).l 0).l 1).r 0).r 1).r 3).l 1).l 3).r 4).l 0).l 3).r 4).r 1).l 0).l 1).l 3).r 2).l 2).r 4).r 0).l 2).l 1).r 4).r 0).l 2).r 1).r 4).r 0).r 1).r 0).ok := by
  apply Job.checked _ 15 0x5318c1018c608026318c1000c63182000485318263048631820318c1004c630406318200900631820318063002431826304c609006304c6098c100086304c6098c1200c6098c131820010202252049043298c4318813188631026310c6304803182631820204003180630026300c60048840508090c6098c131824018c13188631020218c1318263048031826310c6204040880948044184033182631820318c101003298c4318813188631086310c6210202a1004200142024318c1018c0218c03180131804018c6080c6090c6018c0098c12002231806218c031026300c431806204044a482180c6218c609006310c6204c63040630484015080a101218c6080c630004318063002631801200c63040631820218c03180131806300240044948046300c431806204c601886300c40808300466310c6018c408064
  decide +kernel

theorem check_llllllrrrllrllrrlllrlrrllrrr : (((((((((((((((((((((((((((((curveJob false).l 0).l 2).l 1).l 2).l 0).l 1).r 0).r 1).r 3).l 1).l 3).r 4).l 0).l 3).r 4).r 1).l 0).l 1).l 3).r 2).l 2).r 4).r 0).l 2).l 1).r 4).r 0).r 2).ok := by
  apply Job.checked _ 8 0x8405082210008108081004202840424420280a08840504085080a08840424
  decide +kernel

theorem check_llllllrrrllrllrrlllrlrrlrl : (((((((((((((((((((((((((((curveJob false).l 0).l 2).l 1).l 2).l 0).l 1).r 0).r 1).r 3).l 1).l 3).r 4).l 0).l 3).r 4).r 1).l 0).l 1).l 3).r 2).l 2).r 4).r 0).l 2).r 1).l 4).ok := by
  apply Job.checked _ 13 0x21014202142024298c4318803188631001318063002431886018c430026300c1200c6218c4018c431880098c031801218c4300c6218013182400466304c630020198c0318013182431806200c6018c0098c1218c031001018c1310c60988031826218c1310003182630406304063048031826218c131006304c43182620006310c031886004c60900131826218c031006300c431881098c0310c60188100026300c431806204c601886300c4080c621806310c0080c601886300c4098c0310c601881018c13182032020004823182840408021014048840488405044208141020
  decide +kernel

theorem check_llllllrrrllrllrrlllrlrrlrrl : ((((((((((((((((((((((((((((curveJob false).l 0).l 2).l 1).l 2).l 0).l 1).r 0).r 1).r 3).l 1).l 3).r 4).l 0).l 3).r 4).r 1).l 0).l 1).l 3).r 2).l 2).r 4).r 0).l 2).r 1).r 4).l 0).ok := by
  apply Job.checked _ 13 0x210142104320814a520008c60a446310864112920801425241212920826304c60188100048404c60a44630086488c4018c031801318043180620026310c6200c6218c4004884a402310c62188131806218c03102000826400c8204c621806300c03102142101080084050808508090c6018c0098c0218c031006300c6004c6010c601880098c4318813182630400018c0310c60188031806200c601886300c4018c0310013188631026304c608000098c431880318863100131806300203188631006310c620026300c600401208c601806218c0410284050401900411004208820420098c0310c60188131826218c1310013182631026304c4081080a1014102031826218c131026304c431806204063050432008204084110100482
  decide +kernel

theorem check_llllllrrrllrllrrlllrlrrlrrrlll : (((((((((((((((((((((((((((((((curveJob false).l 0).l 2).l 1).l 2).l 0).l 1).r 0).r 1).r 3).l 1).l 3).r 4).l 0).l 3).r 4).r 1).l 0).l 1).l 3).r 2).l 2).r 4).r 0).l 2).r 1).r 4).r 0).l 2).l 1).l 4).ok := by
  apply Job.checked _ 13 0x14c601886300c4098c1310c609880018c1310c60988031826218c131000018c0310c60188131806218c03102031806218c031026304c43182620000098c03180431806300803180630086300c4004833180620ca6304c431826200c6218c4080c601886300c4080c609886304c4018c431881018c1310c60988000466300c4198c0310c6018813188630420200a6300c431806204c601886300c4080c601886300c4098c1310c609880000c601886300c4098c0310c601881018c0310c60188131826218c131000004c6018c0218c031006304c6090c601880090663182041844194a6310c031886004c6018c0090c6018c0098c0200c621806310c0098c031801218c0318013182400463318063008331806218c031026304c608404004c6218c4098c431881098c0310c601881018c13182031820218c13180131806080c6018c009006304c431826204c601886300c4080c621806310c0090c6098c1018c1018c03180120020
  decide +kernel

theorem check_llllllrrrllrllrrlllrlrrlrrrllrll : (((((((((((((((((((((((((((((((((curveJob false).l 0).l 2).l 1).l 2).l 0).l 1).r 0).r 1).r 3).l 1).l 3).r 4).l 0).l 3).r 4).r 1).l 0).l 1).l 3).r 2).l 2).r 4).r 0).l 2).r 1).r 4).r 0).l 2).l 1).r 4).l 0).l 1).ok := by
  apply Job.checked _ 15 0x14a6300c431806204c6218c4080c601886300c4080c601886300c4098c431881018c0310c601881004c6018c0218c031006300c6010c601880090c6218c4098c431881098c0310c601881018c4318803188631001200a6300c431806204c6218c4080c6018c0098c1200c601886300c4098c431881018c03180131824004c6098c1218c131006304c6010c601880090c6098c1218c131006304c6010c601880098c43188031886310012006118d080a088405040a10122529004c6018c0201260a4c1218c13182400526018c0018c131820090463046818ca53188631006310c620026300c600486300c6004c609006310c6200c6218c4004c6018c0090c6018c0098c120023198c431881318863102019108220284042840486304c6084c6098c1000c6018c0090c6018c0098c1200c609886304c4098c0310c601881018c0318013182400446310c6204c6218c4084c601886300c408080
  decide +kernel

theorem check_llllllrrrllrllrrlllrlrrlrrrllrlr : (((((((((((((((((((((((((((((((((curveJob false).l 0).l 2).l 1).l 2).l 0).l 1).r 0).r 1).r 3).l 1).l 3).r 4).l 0).l 3).r 4).r 1).l 0).l 1).l 3).r 2).l 2).r 4).r 0).l 2).r 1).r 4).r 0).l 2).l 1).r 4).l 0).r 1).ok := by
  apply Job.checked _ 16 0x52a10131886018c430026300c600486300c6004c601006310c031886004c6018c0090c6018c0098c0200224a40231806218c031006300c431806200243188631026304c608406300c43180620406310c6200c6218c40048031806218c031026310c620406304c43180620006300c431806204c6218c4080c609886300c400026310c6080c6018803180630086300c400486310c6204c6218c4084c601886300c4080c6218c4018c4318800900118cc601886310c601881098c0310c6018863008100ca53188631006310c620026300c600486300c6004c609006310c6200c6218c4004c6018c0090c6018c0098c120023198c0310c6018c0004643182630426304c608006304c608086300c6004c609006304c6084c6098c1000c6018c0090c6018c0098c120026304c6010c6018803188631026300c400480
  decide +kernel

theorem check_llllllrrrllrllrrlllrlrrlrrrllrl : ((((((((((((((((((((((((((((((((curveJob false).l 0).l 2).l 1).l 2).l 0).l 1).r 0).r 1).r 3).l 1).l 3).r 4).l 0).l 3).r 4).r 1).l 0).l 1).l 3).r 2).l 2).r 4).r 0).l 2).r 1).r 4).r 0).l 2).l 1).r 4).l 0).ok :=
  Job.join _ 1 check_llllllrrrllrllrrlllrlrrlrrrllrll check_llllllrrrllrllrrlllrlrrlrrrllrlr

theorem check_llllllrrrllrllrrlllrlrrlrrrllrrlll : (((((((((((((((((((((((((((((((((((curveJob false).l 0).l 2).l 1).l 2).l 0).l 1).r 0).r 1).r 3).l 1).l 3).r 4).l 0).l 3).r 4).r 1).l 0).l 1).l 3).r 2).l 2).r 4).r 0).l 2).r 1).r 4).r 0).l 2).l 1).r 4).r 0).l 1).l 0).l 4).ok := by
  apply Job.checked _ 11 0x5298c0310c60188131806218c03102031806218c031026300c4318062040031806218c031026310c62040431806218c031006300c43180620026310c03188631001200c601886304c4098c0310c609881018c0310c60988131806218c031020018c0310c6200c60188631001218c13182431826200c6018c0218c0310013188631006310c620024004633182631026310c620403
  decide +kernel

theorem check_llllllrrrllrllrrlllrlrrlrrrllrrllrl : ((((((((((((((((((((((((((((((((((((curveJob false).l 0).l 2).l 1).l 2).l 0).l 1).r 0).r 1).r 3).l 1).l 3).r 4).l 0).l 3).r 4).r 1).l 0).l 1).l 3).r 2).l 2).r 4).r 0).l 2).r 1).r 4).r 0).l 2).l 1).r 4).r 0).l 1).l 0).r 4).l 3).ok := by
  apply Job.checked _ 5 0x18c431806204c601886304c4080c60188630086304c43182620020
  decide +kernel

theorem check_llllllrrrllrllrrlllrlrrlrrrllrrllrrllll : ((((((((((((((((((((((((((((((((((((((((curveJob false).l 0).l 2).l 1).l 2).l 0).l 1).r 0).r 1).r 3).l 1).l 3).r 4).l 0).l 3).r 4).r 1).l 0).l 1).l 3).r 2).l 2).r 4).r 0).l 2).r 1).r 4).r 0).l 2).l 1).r 4).r 0).l 1).l 0).r 4).r 3).l 3).l 3).l 1).l 0).ok := by
  apply Job.checked _ 11 0x2101318063002630486304c601006300c6004c6090c6098c020026304c43188031826218c400486300c43180431806218c0204c609886304c408006300c6004c6090c6098c0200c6018c0098c1218c131804004c60188631006304c431880090c60188630086300c431804098c4310c621881000224a4294840231806218c031026310c620406304c43180620006300c431806204c6218c4080c601886300c408024
  decide +kernel

theorem check_llllllrrrllrllrrlllrlrrlrrrllrrllrrlllr : ((((((((((((((((((((((((((((((((((((((((curveJob false).l 0).l 2).l 1).l 2).l 0).l 1).r 0).r 1).r 3).l 1).l 3).r 4).l 0).l 3).r 4).r 1).l 0).l 1).l 3).r 2).l 2).r 4).r 0).l 2).r 1).r 4).r 0).l 2).l 1).r 4).r 0).l 1).l 0).r 4).r 3).l 3).l 3).l 1).r 0).ok := by
  apply Job.checked _ 13 0x8405084040442028081080a088404243182630406310c6204c6300863182408006304c6218c4080c6218c4098c0310c60188100086318203182431806218c03102031806218c031026310c601881000c63008630486310c43188620406300c431806204c601886300c408001318063002630086304c601006300c6004c6010c6098c020024018c1318243188631824018c1318c10102031826310c620406310c6204c601886300c408004318c0218c1218c4310c621881018c1310c60988131806218c031020018c43188131886310203188630086300c431804080c609886304c4098c0310c60188100026300c6004c6010c6098c0200c6018c0098c0218c131804004800892948022420080a101218c0310c60188131806218c0310203188631006310c62002431806218c4018c0310c620026310c0318860048031806218c031006300c43182620026310c6200c6218c400486300c43188031806218c4004c621806310c0090011252900444
  decide +kernel

theorem check_llllllrrrllrllrrlllrlrrlrrrllrrllrrlll : (((((((((((((((((((((((((((((((((((((((curveJob false).l 0).l 2).l 1).l 2).l 0).l 1).r 0).r 1).r 3).l 1).l 3).r 4).l 0).l 3).r 4).r 1).l 0).l 1).l 3).r 2).l 2).r 4).r 0).l 2).r 1).r 4).r 0).l 2).l 1).r 4).r 0).l 1).l 0).r 4).r 3).l 3).l 3).l 1).ok :=
  Job.join _ 0 check_llllllrrrllrllrrlllrlrrlrrrllrrllrrllll check_llllllrrrllrllrrlllrlrrlrrrllrrllrrlllr

theorem check_llllllrrrllrllrrlllrlrrlrrrllrrllrrllrl : ((((((((((((((((((((((((((((((((((((((((curveJob false).l 0).l 2).l 1).l 2).l 0).l 1).r 0).r 1).r 3).l 1).l 3).r 4).l 0).l 3).r 4).r 1).l 0).l 1).l 3).r 2).l 2).r 4).r 0).l 2).r 1).r 4).r 0).l 2).l 1).r 4).r 0).l 1).l 0).r 4).r 3).l 3).l 3).r 1).l 0).ok := by
  apply Job.checked _ 11 0x84050431826218c031006310c620406300c6004c6090c6098c020026300c43188031826218c400486300c43188031806218c4004c621806310c009006300c6004c6090c6098c0200c6018c0098c1218c131804004c60988631006300c431880090c60188631006300c431880098c4300c621801200224a52000908098c4300c621801318063002431806300263008031886018c430026300c600486300c6004c6010011252900444
  decide +kernel

theorem check_llllllrrrllrllrrlllrlrrlrrrllrrllrrllrr : ((((((((((((((((((((((((((((((((((((((((curveJob false).l 0).l 2).l 1).l 2).l 0).l 1).r 0).r 1).r 3).l 1).l 3).r 4).l 0).l 3).r 4).r 1).l 0).l 1).l 3).r 2).l 2).r 4).r 0).l 2).r 1).r 4).r 0).l 2).l 1).r 4).r 0).l 1).l 0).r 4).r 3).l 3).l 3).r 1).r 0).ok := by
  apply Job.checked _ 13 0x840508021080100840504021084048042008080284200042024420204200840088004823182630486300c6084c6304063182009006304c630404318c1018c0218c6080c60902022524118c131826304003182630404318263040630406300c60048031826304c608006304c608086310c031886004c6018c0090014a40231806218c031026300c43180620406310c6204c6098c108004018c131820318263042631804318c0204003182631820218c43188131806218c031020010c6098c131820018c131820218c4300c6218013180630024018c6080c6218c4080c6098c1010c621806310c0098c031801200294a401118c0310c601880318863102031806218c031006310c62040120022420880a1010a101218c4318813188631020318c0098c1010c6218c4018c431880098c031801200c601886300c4098c0310c601881018c1318203182630400218c0310c6200c6018863100131886018c430024004444a48949002
  decide +kernel

theorem check_llllllrrrllrllrrlllrlrrlrrrllrrllrrllr : (((((((((((((((((((((((((((((((((((((((curveJob false).l 0).l 2).l 1).l 2).l 0).l 1).r 0).r 1).r 3).l 1).l 3).r 4).l 0).l 3).r 4).r 1).l 0).l 1).l 3).r 2).l 2).r 4).r 0).l 2).r 1).r 4).r 0).l 2).l 1).r 4).r 0).l 1).l 0).r 4).r 3).l 3).l 3).r 1).ok :=
  Job.join _ 0 check_llllllrrrllrllrrlllrlrrlrrrllrrllrrllrl check_llllllrrrllrllrrlllrlrrlrrrllrrllrrllrr

theorem check_llllllrrrllrllrrlllrlrrlrrrllrrllrrll : ((((((((((((((((((((((((((((((((((((((curveJob false).l 0).l 2).l 1).l 2).l 0).l 1).r 0).r 1).r 3).l 1).l 3).r 4).l 0).l 3).r 4).r 1).l 0).l 1).l 3).r 2).l 2).r 4).r 0).l 2).r 1).r 4).r 0).l 2).l 1).r 4).r 0).l 1).l 0).r 4).r 3).l 3).l 3).ok :=
  Job.join _ 1 check_llllllrrrllrllrrlllrlrrlrrrllrrllrrlll check_llllllrrrllrllrrlllrlrrlrrrllrrllrrllr

theorem check_llllllrrrllrllrrlllrlrrlrrrllrrllrrlr : ((((((((((((((((((((((((((((((((((((((curveJob false).l 0).l 2).l 1).l 2).l 0).l 1).r 0).r 1).r 3).l 1).l 3).r 4).l 0).l 3).r 4).r 1).l 0).l 1).l 3).r 2).l 2).r 4).r 0).l 2).r 1).r 4).r 0).l 2).l 1).r 4).r 0).l 1).l 0).r 4).r 3).l 3).r 3).ok := by
  apply Job.checked _ 0 0x5
  decide +kernel

theorem check_llllllrrrllrllrrlllrlrrlrrrllrrllrrl : (((((((((((((((((((((((((((((((((((((curveJob false).l 0).l 2).l 1).l 2).l 0).l 1).r 0).r 1).r 3).l 1).l 3).r 4).l 0).l 3).r 4).r 1).l 0).l 1).l 3).r 2).l 2).r 4).r 0).l 2).r 1).r 4).r 0).l 2).l 1).r 4).r 0).l 1).l 0).r 4).r 3).l 3).ok :=
  Job.join _ 3 check_llllllrrrllrllrrlllrlrrlrrrllrrllrrll check_llllllrrrllrllrrlllrlrrlrrrllrrllrrlr

theorem check_llllllrrrllrllrrlllrlrrlrrrllrrllrrr : (((((((((((((((((((((((((((((((((((((curveJob false).l 0).l 2).l 1).l 2).l 0).l 1).r 0).r 1).r 3).l 1).l 3).r 4).l 0).l 3).r 4).r 1).l 0).l 1).l 3).r 2).l 2).r 4).r 0).l 2).r 1).r 4).r 0).l 2).l 1).r 4).r 0).l 1).l 0).r 4).r 3).r 3).ok := by
  apply Job.checked _ 0 0x5
  decide +kernel

theorem check_llllllrrrllrllrrlllrlrrlrrrllrrllrr : ((((((((((((((((((((((((((((((((((((curveJob false).l 0).l 2).l 1).l 2).l 0).l 1).r 0).r 1).r 3).l 1).l 3).r 4).l 0).l 3).r 4).r 1).l 0).l 1).l 3).r 2).l 2).r 4).r 0).l 2).r 1).r 4).r 0).l 2).l 1).r 4).r 0).l 1).l 0).r 4).r 3).ok :=
  Job.join _ 3 check_llllllrrrllrllrrlllrlrrlrrrllrrllrrl check_llllllrrrllrllrrlllrlrrlrrrllrrllrrr

theorem check_llllllrrrllrllrrlllrlrrlrrrllrrllr : (((((((((((((((((((((((((((((((((((curveJob false).l 0).l 2).l 1).l 2).l 0).l 1).r 0).r 1).r 3).l 1).l 3).r 4).l 0).l 3).r 4).r 1).l 0).l 1).l 3).r 2).l 2).r 4).r 0).l 2).r 1).r 4).r 0).l 2).l 1).r 4).r 0).l 1).l 0).r 4).ok :=
  Job.join _ 3 check_llllllrrrllrllrrlllrlrrlrrrllrrllrl check_llllllrrrllrllrrlllrlrrlrrrllrrllrr

theorem check_llllllrrrllrllrrlllrlrrlrrrllrrll : ((((((((((((((((((((((((((((((((((curveJob false).l 0).l 2).l 1).l 2).l 0).l 1).r 0).r 1).r 3).l 1).l 3).r 4).l 0).l 3).r 4).r 1).l 0).l 1).l 3).r 2).l 2).r 4).r 0).l 2).r 1).r 4).r 0).l 2).l 1).r 4).r 0).l 1).l 0).ok :=
  Job.join _ 4 check_llllllrrrllrllrrlllrlrrlrrrllrrlll check_llllllrrrllrllrrlllrlrrlrrrllrrllr

theorem check_llllllrrrllrllrrlllrlrrlrrrllrrlr : ((((((((((((((((((((((((((((((((((curveJob false).l 0).l 2).l 1).l 2).l 0).l 1).r 0).r 1).r 3).l 1).l 3).r 4).l 0).l 3).r 4).r 1).l 0).l 1).l 3).r 2).l 2).r 4).r 0).l 2).r 1).r 4).r 0).l 2).l 1).r 4).r 0).l 1).r 0).ok := by
  apply Job.checked _ 14 0x53188631026310c6204c6218c408405318263048631820318c1004c6304063182009006304c6018c0090c6098c131824018c1318c408086304c6098c1200c6098c4318810102020ca6304c6090c63040631820098c6080c630401200c6098c031801218c1318263048031826310c62040431826304c609006304c6098c100081010614a4894902200cc6098c13182400ca6310c6204c6098c4218c431884080a6304c630404318263040431806218c031026300c4318062040031806218c031006300c431806200241a524100c6218c4098c4318843188631081014c63040630086300c6004c6090063182031804318063002630080098c0310c60188131806218c03102020d2920801198c13182620064
  decide +kernel

theorem check_llllllrrrllrllrrlllrlrrlrrrllrrl : (((((((((((((((((((((((((((((((((curveJob false).l 0).l 2).l 1).l 2).l 0).l 1).r 0).r 1).r 3).l 1).l 3).r 4).l 0).l 3).r 4).r 1).l 0).l 1).l 3).r 2).l 2).r 4).r 0).l 2).r 1).r 4).r 0).l 2).l 1).r 4).r 0).l 1).ok :=
  Job.join _ 0 check_llllllrrrllrllrrlllrlrrlrrrllrrll check_llllllrrrllrllrrlllrlrrlrrrllrrlr

theorem check_llllllrrrllrllrrlllrlrrlrrrllrrrll : (((((((((((((((((((((((((((((((((((curveJob false).l 0).l 2).l 1).l 2).l 0).l 1).r 0).r 1).r 3).l 1).l 3).r 4).l 0).l 3).r 4).r 1).l 0).l 1).l 3).r 2).l 2).r 4).r 0).l 2).r 1).r 4).r 0).l 2).l 1).r 4).r 0).r 1).l 0).l 4).ok := by
  apply Job.checked _ 13 0x52a10142001420244a4093002630086300c6004c60100930126004c6010c6018c0098c02002231806218c031026310c6204044a48231806218c031026310c620406304c6080c608080194c601886300c4098c0310c601881018c0310c60188131806218c031020018c0310c601881318863102022524118c0310c601881318863102031886018c43002400c2331806218c131003
  decide +kernel

theorem check_llllllrrrllrllrrlllrlrrlrrrllrrrlrl : ((((((((((((((((((((((((((((((((((((curveJob false).l 0).l 2).l 1).l 2).l 0).l 1).r 0).r 1).r 3).l 1).l 3).r 4).l 0).l 3).r 4).r 1).l 0).l 1).l 3).r 2).l 2).r 4).r 0).l 2).r 1).r 4).r 0).l 2).l 1).r 4).r 0).r 1).l 0).r 4).l 3).ok := by
  apply Job.checked _ 5 0x18c0310c60188131806218c43180620420
  decide +kernel

theorem check_llllllrrrllrllrrlllrlrrlrrrllrrrlrrllll : ((((((((((((((((((((((((((((((((((((((((curveJob false).l 0).l 2).l 1).l 2).l 0).l 1).r 0).r 1).r 3).l 1).l 3).r 4).l 0).l 3).r 4).r 1).l 0).l 1).l 3).r 2).l 2).r 4).r 0).l 2).r 1).r 4).r 0).l 2).l 1).r 4).r 0).r 1).l 0).r 4).r 3).l 3).l 1).l 3).l 0).ok := by
  apply Job.checked _ 11 0x210140508090c609886304c4098c0310c601881018c0310c6218c100406310c6204c6098c100086300c43188031806218c4004c621806310c009006304c431806200c6218c1000c609886300c4018c431820004c60988631006300c431880090c60188631006300c431880098c4300c621801200224a40242026310c031886004c6018c0090c6018c0098c0200c621806310c0098c031801218c031801318040044948044
  decide +kernel

theorem check_llllllrrrllrllrrlllrlrrlrrrllrrrlrrlllr : ((((((((((((((((((((((((((((((((((((((((curveJob false).l 0).l 2).l 1).l 2).l 0).l 1).r 0).r 1).r 3).l 1).l 3).r 4).l 0).l 3).r 4).r 1).l 0).l 1).l 3).r 2).l 2).r 4).r 0).l 2).r 1).r 4).r 0).l 2).l 1).r 4).r 0).r 1).l 0).r 4).r 3).l 3).l 1).l 3).r 0).ok := by
  apply Job.checked _ 13 0x841101420884050822101090084050809108220214202809008405080a101404804202840028404800a100404683110620508404814200822100410284010442081081080a08840420209290a521225204a421325202192601020025214a4204a40948426491260188100089125243248149806218c0310203180630026300c6004803188631026300c4318062040631801318203180630024004c6018c0218c031006318013180431806200244a482018c131824318263002649820318c1004803188631026310c6204c601886300c408004488c6218c4098c0310c601881018c131820318203180630024018c131826304003180630024318263040630406300c6004800a520118c0310c60188131806218c03102031806218c43182008080089080a08822101411040a104411080a0810a520311290188131886218c4310203188631026304c608006300c60048031886218c431026310c43188620406310c6204c6098c1000c6018c0090011112948002
  decide +kernel

theorem check_llllllrrrllrllrrlllrlrrlrrrllrrrlrrlll : (((((((((((((((((((((((((((((((((((((((curveJob false).l 0).l 2).l 1).l 2).l 0).l 1).r 0).r 1).r 3).l 1).l 3).r 4).l 0).l 3).r 4).r 1).l 0).l 1).l 3).r 2).l 2).r 4).r 0).l 2).r 1).r 4).r 0).l 2).l 1).r 4).r 0).r 1).l 0).r 4).r 3).l 3).l 1).l 3).ok :=
  Job.join _ 0 check_llllllrrrllrllrrlllrlrrlrrrllrrrlrrllll check_llllllrrrllrllrrlllrlrrlrrrllrrrlrrlllr

theorem check_llllllrrrllrllrrlllrlrrlrrrllrrrlrrllr : (((((((((((((((((((((((((((((((((((((((curveJob false).l 0).l 2).l 1).l 2).l 0).l 1).r 0).r 1).r 3).l 1).l 3).r 4).l 0).l 3).r 4).r 1).l 0).l 1).l 3).r 2).l 2).r 4).r 0).l 2).r 1).r 4).r 0).l 2).l 1).r 4).r 0).r 1).l 0).r 4).r 3).l 3).l 1).r 3).ok := by
  apply Job.checked _ 0 0x5
  decide +kernel

theorem check_llllllrrrllrllrrlllrlrrlrrrllrrrlrrll : ((((((((((((((((((((((((((((((((((((((curveJob false).l 0).l 2).l 1).l 2).l 0).l 1).r 0).r 1).r 3).l 1).l 3).r 4).l 0).l 3).r 4).r 1).l 0).l 1).l 3).r 2).l 2).r 4).r 0).l 2).r 1).r 4).r 0).l 2).l 1).r 4).r 0).r 1).l 0).r 4).r 3).l 3).l 1).ok :=
  Job.join _ 3 check_llllllrrrllrllrrlllrlrrlrrrllrrrlrrlll check_llllllrrrllrllrrlllrlrrlrrrllrrrlrrllr

theorem check_llllllrrrllrllrrlllrlrrlrrrllrrrlrrlrll : ((((((((((((((((((((((((((((((((((((((((curveJob false).l 0).l 2).l 1).l 2).l 0).l 1).r 0).r 1).r 3).l 1).l 3).r 4).l 0).l 3).r 4).r 1).l 0).l 1).l 3).r 2).l 2).r 4).r 0).l 2).r 1).r 4).r 0).l 2).l 1).r 4).r 0).r 1).l 0).r 4).r 3).l 3).r 1).l 3).l 0).ok := by
  apply Job.checked _ 11 0x8405080a08131886300c4098c0310c601880098c0310c601881018c4318813182630400218c431881318263040031806310c009006304c431826204c601886300c4080c601886300c4080c6218c4098c131820010c6218c4018c0310c620026310c031886004800890822026300c6004c6018c0090c6018c0098c0200c6018c0098c031801218c03180131804004444a40948082
  decide +kernel

theorem check_llllllrrrllrllrrlllrlrrlrrrllrrrlrrlrlr : ((((((((((((((((((((((((((((((((((((((((curveJob false).l 0).l 2).l 1).l 2).l 0).l 1).r 0).r 1).r 3).l 1).l 3).r 4).l 0).l 3).r 4).r 1).l 0).l 1).l 3).r 2).l 2).r 4).r 0).l 2).r 1).r 4).r 0).l 2).l 1).r 4).r 0).r 1).l 0).r 4).r 3).l 3).r 1).l 3).r 0).ok := by
  apply Job.checked _ 13 0x18c6090c6098c4018c431881080c6218c4098c4318813188631020010a84a402420094904131806218c031020318284890910406300c600486304c6080c609001198c1318c008066310c6204c6218c4080c601886300c4080803182630486300c6080c6098c608084018c4318813188631026310c620400218c14180820108081080a08432028404080210120529480294912920406300c6004c6018c009009481292052901889480c4080c6018c0098c03180120029108c6218c4098c431881018c0310c601881010013182630406304c608006300c600486304c6080c6098c1000c6098c101006300c6084c6018c1080c6018c0090c6018c1098c131820018c131820200244a482
  decide +kernel

theorem check_llllllrrrllrllrrlllrlrrlrrrllrrrlrrlrl : (((((((((((((((((((((((((((((((((((((((curveJob false).l 0).l 2).l 1).l 2).l 0).l 1).r 0).r 1).r 3).l 1).l 3).r 4).l 0).l 3).r 4).r 1).l 0).l 1).l 3).r 2).l 2).r 4).r 0).l 2).r 1).r 4).r 0).l 2).l 1).r 4).r 0).r 1).l 0).r 4).r 3).l 3).r 1).l 3).ok :=
  Job.join _ 0 check_llllllrrrllrllrrlllrlrrlrrrllrrrlrrlrll check_llllllrrrllrllrrlllrlrrlrrrllrrrlrrlrlr

theorem check_llllllrrrllrllrrlllrlrrlrrrllrrrlrrlrr : (((((((((((((((((((((((((((((((((((((((curveJob false).l 0).l 2).l 1).l 2).l 0).l 1).r 0).r 1).r 3).l 1).l 3).r 4).l 0).l 3).r 4).r 1).l 0).l 1).l 3).r 2).l 2).r 4).r 0).l 2).r 1).r 4).r 0).l 2).l 1).r 4).r 0).r 1).l 0).r 4).r 3).l 3).r 1).r 3).ok := by
  apply Job.checked _ 0 0x5
  decide +kernel

theorem check_llllllrrrllrllrrlllrlrrlrrrllrrrlrrlr : ((((((((((((((((((((((((((((((((((((((curveJob false).l 0).l 2).l 1).l 2).l 0).l 1).r 0).r 1).r 3).l 1).l 3).r 4).l 0).l 3).r 4).r 1).l 0).l 1).l 3).r 2).l 2).r 4).r 0).l 2).r 1).r 4).r 0).l 2).l 1).r 4).r 0).r 1).l 0).r 4).r 3).l 3).r 1).ok :=
  Job.join _ 3 check_llllllrrrllrllrrlllrlrrlrrrllrrrlrrlrl check_llllllrrrllrllrrlllrlrrlrrrllrrrlrrlrr

theorem check_llllllrrrllrllrrlllrlrrlrrrllrrrlrrl : (((((((((((((((((((((((((((((((((((((curveJob false).l 0).l 2).l 1).l 2).l 0).l 1).r 0).r 1).r 3).l 1).l 3).r 4).l 0).l 3).r 4).r 1).l 0).l 1).l 3).r 2).l 2).r 4).r 0).l 2).r 1).r 4).r 0).l 2).l 1).r 4).r 0).r 1).l 0).r 4).r 3).l 3).ok :=
  Job.join _ 1 check_llllllrrrllrllrrlllrlrrlrrrllrrrlrrll check_llllllrrrllrllrrlllrlrrlrrrllrrrlrrlr

theorem check_llllllrrrllrllrrlllrlrrlrrrllrrrlrrr : (((((((((((((((((((((((((((((((((((((curveJob false).l 0).l 2).l 1).l 2).l 0).l 1).r 0).r 1).r 3).l 1).l 3).r 4).l 0).l 3).r 4).r 1).l 0).l 1).l 3).r 2).l 2).r 4).r 0).l 2).r 1).r 4).r 0).l 2).l 1).r 4).r 0).r 1).l 0).r 4).r 3).r 3).ok := by
  apply Job.checked _ 0 0x5
  decide +kernel

theorem check_llllllrrrllrllrrlllrlrrlrrrllrrrlrr : ((((((((((((((((((((((((((((((((((((curveJob false).l 0).l 2).l 1).l 2).l 0).l 1).r 0).r 1).r 3).l 1).l 3).r 4).l 0).l 3).r 4).r 1).l 0).l 1).l 3).r 2).l 2).r 4).r 0).l 2).r 1).r 4).r 0).l 2).l 1).r 4).r 0).r 1).l 0).r 4).r 3).ok :=
  Job.join _ 3 check_llllllrrrllrllrrlllrlrrlrrrllrrrlrrl check_llllllrrrllrllrrlllrlrrlrrrllrrrlrrr

theorem check_llllllrrrllrllrrlllrlrrlrrrllrrrlr : (((((((((((((((((((((((((((((((((((curveJob false).l 0).l 2).l 1).l 2).l 0).l 1).r 0).r 1).r 3).l 1).l 3).r 4).l 0).l 3).r 4).r 1).l 0).l 1).l 3).r 2).l 2).r 4).r 0).l 2).r 1).r 4).r 0).l 2).l 1).r 4).r 0).r 1).l 0).r 4).ok :=
  Job.join _ 3 check_llllllrrrllrllrrlllrlrrlrrrllrrrlrl check_llllllrrrllrllrrlllrlrrlrrrllrrrlrr

theorem check_llllllrrrllrllrrlllrlrrlrrrllrrrl : ((((((((((((((((((((((((((((((((((curveJob false).l 0).l 2).l 1).l 2).l 0).l 1).r 0).r 1).r 3).l 1).l 3).r 4).l 0).l 3).r 4).r 1).l 0).l 1).l 3).r 2).l 2).r 4).r 0).l 2).r 1).r 4).r 0).l 2).l 1).r 4).r 0).r 1).l 0).ok :=
  Job.join _ 4 check_llllllrrrllrllrrlllrlrrlrrrllrrrll check_llllllrrrllrllrrlllrlrrlrrrllrrrlr

theorem check_llllllrrrllrllrrlllrlrrlrrrllrrrr : ((((((((((((((((((((((((((((((((((curveJob false).l 0).l 2).l 1).l 2).l 0).l 1).r 0).r 1).r 3).l 1).l 3).r 4).l 0).l 3).r 4).r 1).l 0).l 1).l 3).r 2).l 2).r 4).r 0).l 2).r 1).r 4).r 0).l 2).l 1).r 4).r 0).r 1).r 0).ok := by
  apply Job.checked _ 14 0x14c6218c4098c4318813188631021018c131824318863102631824318c12040031826300c60048631824318c1204c63008630486318043182408004298c1318243182631820218c6080c630401200c6098c031801218c1318c0010c6098c1010c6098c131824018c131820204041852908806304c6098c1200c6098c431881010c6218c4018c0310c601880018c43188031806218c031000098c0310c60188031806218c03100120129008c6098c131824018c13188631020218c431880318863102131806218c031026300c4318062040031806218c031006300c43180620024025201048331826304c609006304c608083
  decide +kernel

theorem check_llllllrrrllrllrrlllrlrrlrrrllrrr : (((((((((((((((((((((((((((((((((curveJob false).l 0).l 2).l 1).l 2).l 0).l 1).r 0).r 1).r 3).l 1).l 3).r 4).l 0).l 3).r 4).r 1).l 0).l 1).l 3).r 2).l 2).r 4).r 0).l 2).r 1).r 4).r 0).l 2).l 1).r 4).r 0).r 1).ok :=
  Job.join _ 0 check_llllllrrrllrllrrlllrlrrlrrrllrrrl check_llllllrrrllrllrrlllrlrrlrrrllrrrr

theorem check_llllllrrrllrllrrlllrlrrlrrrllrr : ((((((((((((((((((((((((((((((((curveJob false).l 0).l 2).l 1).l 2).l 0).l 1).r 0).r 1).r 3).l 1).l 3).r 4).l 0).l 3).r 4).r 1).l 0).l 1).l 3).r 2).l 2).r 4).r 0).l 2).r 1).r 4).r 0).l 2).l 1).r 4).r 0).ok :=
  Job.join _ 1 check_llllllrrrllrllrrlllrlrrlrrrllrrl check_llllllrrrllrllrrlllrlrrlrrrllrrr

theorem check_llllllrrrllrllrrlllrlrrlrrrllr : (((((((((((((((((((((((((((((((curveJob false).l 0).l 2).l 1).l 2).l 0).l 1).r 0).r 1).r 3).l 1).l 3).r 4).l 0).l 3).r 4).r 1).l 0).l 1).l 3).r 2).l 2).r 4).r 0).l 2).r 1).r 4).r 0).l 2).l 1).r 4).ok :=
  Job.join _ 0 check_llllllrrrllrllrrlllrlrrlrrrllrl check_llllllrrrllrllrrlllrlrrlrrrllrr

theorem check_llllllrrrllrllrrlllrlrrlrrrll : ((((((((((((((((((((((((((((((curveJob false).l 0).l 2).l 1).l 2).l 0).l 1).r 0).r 1).r 3).l 1).l 3).r 4).l 0).l 3).r 4).r 1).l 0).l 1).l 3).r 2).l 2).r 4).r 0).l 2).r 1).r 4).r 0).l 2).l 1).ok :=
  Job.join _ 4 check_llllllrrrllrllrrlllrlrrlrrrlll check_llllllrrrllrllrrlllrlrrlrrrllr

theorem check_llllllrrrllrllrrlllrlrrlrrrlrll : ((((((((((((((((((((((((((((((((curveJob false).l 0).l 2).l 1).l 2).l 0).l 1).r 0).r 1).r 3).l 1).l 3).r 4).l 0).l 3).r 4).r 1).l 0).l 1).l 3).r 2).l 2).r 4).r 0).l 2).r 1).r 4).r 0).l 2).r 1).l 0).l 4).ok := by
  apply Job.checked _ 7 0x840522324463102142520121290082042520118c0300243188630426304c608006300c6004803188631026310c620426300c43180620406304c6080c608086310c6200c6218c4004c6018c009001
  decide +kernel

theorem check_llllllrrrllrllrrlllrlrrlrrrlrlr : ((((((((((((((((((((((((((((((((curveJob false).l 0).l 2).l 1).l 2).l 0).l 1).r 0).r 1).r 3).l 1).l 3).r 4).l 0).l 3).r 4).r 1).l 0).l 1).l 3).r 2).l 2).r 4).r 0).l 2).r 1).r 4).r 0).l 2).r 1).l 0).r 4).ok := by
  apply Job.checked _ 17 0x14a6310c6018814a48242029490402a129209094904131826300c40804949048410c82052948002004633244631028488c60188100cc640029118c4488c6018891042848909101080a5241040442029481290852902521080c9120a2314410a440118c431806204c601886300c408068488c6200c6218c4084c601886300c408080295084a52400908225244a48010509118c402129208c62002412524119003188600529088c91190048824021094a400121014a52000828304c6098014a52000909480463008008929008c601886300c4098c0310c601881010c621886310c4098c4310c621881098c03112231806218c02040008c66300c431806204c601886300c408065298c131820318c00812231806300244244630026304803182630406304c608006300c600486300c6004c60900118cc6018c0098c120c8840529480294852908009480c4498062040242520118c131800098c131820218c03180131824004c6218c4098c031006304c6010c60188009001
  decide +kernel

theorem check_llllllrrrllrllrrlllrlrrlrrrlrl : (((((((((((((((((((((((((((((((curveJob false).l 0).l 2).l 1).l 2).l 0).l 1).r 0).r 1).r 3).l 1).l 3).r 4).l 0).l 3).r 4).r 1).l 0).l 1).l 3).r 2).l 2).r 4).r 0).l 2).r 1).r 4).r 0).l 2).r 1).l 0).ok :=
  Job.join _ 4 check_llllllrrrllrllrrlllrlrrlrrrlrll check_llllllrrrllrllrrlllrlrrlrrrlrlr

theorem check_llllllrrrllrllrrlllrlrrlrrrlrrl : ((((((((((((((((((((((((((((((((curveJob false).l 0).l 2).l 1).l 2).l 0).l 1).r 0).r 1).r 3).l 1).l 3).r 4).l 0).l 3).r 4).r 1).l 0).l 1).l 3).r 2).l 2).r 4).r 0).l 2).r 1).r 4).r 0).l 2).r 1).r 0).l 4).ok := by
  apply Job.checked _ 12 0x532089490484a48949002020c1489080a44442529000484a520008200a52012122288c6218c4004c6218c4098c43188100088318291210148802488c60a4463048031826218c131006310c620406300c6004c6090013180630086300c4018c0310c60988009006300c0488c60244630081421000a52908046300c600480488c609886304c4018c1310c609880018c1310c60988031826218c131000004c6218c4018c431880018c4318803188630400090c609886304c4018c431881018c03180131824018c1310c609880318863102031806218c031020098c0310c60988031806218c40048008cc601886300c4098c0310c63000620403
  decide +kernel

theorem check_llllllrrrllrllrrlllrlrrlrrrlrrrl : (((((((((((((((((((((((((((((((((curveJob false).l 0).l 2).l 1).l 2).l 0).l 1).r 0).r 1).r 3).l 1).l 3).r 4).l 0).l 3).r 4).r 1).l 0).l 1).l 3).r 2).l 2).r 4).r 0).l 2).r 1).r 4).r 0).l 2).r 1).r 0).r 4).l 3).ok := by
  apply Job.checked _ 8 0x6318c1200c6218c4098c431881000c6304c609006300c431806204c601886300c408001318c1018c031804018c13182031806300c40802431803
  decide +kernel

theorem check_llllllrrrllrllrrlllrlrrlrrrlrrrrllll : (((((((((((((((((((((((((((((((((((((curveJob false).l 0).l 2).l 1).l 2).l 0).l 1).r 0).r 1).r 3).l 1).l 3).r 4).l 0).l 3).r 4).r 1).l 0).l 1).l 3).r 2).l 2).r 4).r 0).l 2).r 1).r 4).r 0).l 2).r 1).r 0).r 4).r 3).l 3).l 1).l 0).l 4).ok := by
  apply Job.checked _ 10 0x15094a4004980930080121294840231886310200a122310c6200c6098863100122446300c43180431806218c0204c621886310c4080032a122318013180431826300803180630026300863180131804004c60188631006300c43188009129208c601886300c4098c431881018c1318203182020061
  decide +kernel

end StatePeaks.Proof.PlanarProof.NearRangeTree
