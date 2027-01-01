module

public import PeakReview.PlanarProof.CurveCheck

/-!
NearRange enclosure, leaves 13942 through 18713 of 45992.
Each natural literal stores five-bit instructions in preorder, low bits first.
A branch consumes both children. Each terminal requires its exact leaf check.
-/

@[expose] public section

namespace StatePeaks.Proof.PlanarProof.NearRangeTree
open StatePeaks.Proof.CorrectionProof

set_option maxHeartbeats 12000000
set_option maxRecDepth 16384

theorem check_llllllrrrllrllrrlllrlrrllrrllrrllrrllllllrrl : (((((((((((((((((((((((((((((((((((((((((((((curveJob false).l 0).l 2).l 1).l 2).l 0).l 1).r 0).r 1).r 3).l 1).l 3).r 4).l 0).l 3).r 4).r 1).l 0).l 1).l 3).r 2).l 2).r 4).r 0).l 2).l 1).r 4).r 0).l 2).l 1).r 4).r 0).l 1).l 0).r 4).r 3).l 3).l 3).l 2).l 1).l 0).l 3).r 4).r 2).l 1).ok := by
  apply Job.checked _ 15 0x14c621886300c431026300c43180620406300c6004c630024018c0310c431806218c0204c601886304c4080c621806310c0098c03180120029484433188631026300c4018c1310c6018803180620024298c0318013180431806200c6018c0098c0218c1310013188631006310c620024180a6300c43180431806218c0204c609886304c4080c621806310c0098c03180120129008c601886300c4098c131881018c4300c621801218c4300c621801318063002402520104c609886300c4018c031006300c6004c6010c601880090c6018c0098c0218c031006300c6004c6010c6018c020026310c6200c60188631001200614a520088c609886304c4098c0310c601881018c0310c601881018c1310c62188131806218c03102031806218c031020090a6304c431886204c601886300c4080c601886300c4080c621886300c431026300c43180620406300c43188631001004c6098c0218c131006304c6010c60188009060
  decide +kernel

theorem check_llllllrrrllrllrrlllrlrrllrrllrrllrrllllllrrr : (((((((((((((((((((((((((((((((((((((((((((((curveJob false).l 0).l 2).l 1).l 2).l 0).l 1).r 0).r 1).r 3).l 1).l 3).r 4).l 0).l 3).r 4).r 1).l 0).l 1).l 3).r 2).l 2).r 4).r 0).l 2).l 1).r 4).r 0).l 2).l 1).r 4).r 0).l 1).l 0).r 4).r 3).l 3).l 3).l 2).l 1).l 0).l 3).r 4).r 2).r 1).ok := by
  apply Job.checked _ 13 0x6300c431806204c6218c4080c601886300c4080c601886304c4098c0310c601881018c0310c601881005223188631026310c620426300c4318062040431886218c431026310c43188620426300c43180431806218c02040031826218c131026300c43180620406300c43180620406304c431886204c601886300c4080c601886300c40802948446310c6204c6218c4084c601886300c408086310c431886204c621886310c4084c60188630086300c431804080014a402318263040631801018c031801218c03180131824018c431880318863100131806300243180630026304800a520110a6300c431826204c601886300c4080c601886300c4080c609886304c4098c0310c601881018c0310c601881004c6218c4098c031006304c6010c60988009060
  decide +kernel

theorem check_llllllrrrllrllrrlllrlrrllrrllrrllrrllllllrr : ((((((((((((((((((((((((((((((((((((((((((((curveJob false).l 0).l 2).l 1).l 2).l 0).l 1).r 0).r 1).r 3).l 1).l 3).r 4).l 0).l 3).r 4).r 1).l 0).l 1).l 3).r 2).l 2).r 4).r 0).l 2).l 1).r 4).r 0).l 2).l 1).r 4).r 0).l 1).l 0).r 4).r 3).l 3).l 3).l 2).l 1).l 0).l 3).r 4).r 2).ok :=
  Job.join _ 1 check_llllllrrrllrllrrlllrlrrllrrllrrllrrllllllrrl check_llllllrrrllrllrrlllrlrrllrrllrrllrrllllllrrr

theorem check_llllllrrrllrllrrlllrlrrllrrllrrllrrlllllr : ((((((((((((((((((((((((((((((((((((((((((curveJob false).l 0).l 2).l 1).l 2).l 0).l 1).r 0).r 1).r 3).l 1).l 3).r 4).l 0).l 3).r 4).r 1).l 0).l 1).l 3).r 2).l 2).r 4).r 0).l 2).l 1).r 4).r 0).l 2).l 1).r 4).r 0).l 1).l 0).r 4).r 3).l 3).l 3).l 2).l 1).l 0).r 3).ok := by
  apply Job.checked _ 0 0x5
  decide +kernel

theorem check_llllllrrrllrllrrlllrlrrllrrllrrllrrllllrl : ((((((((((((((((((((((((((((((((((((((((((curveJob false).l 0).l 2).l 1).l 2).l 0).l 1).r 0).r 1).r 3).l 1).l 3).r 4).l 0).l 3).r 4).r 1).l 0).l 1).l 3).r 2).l 2).r 4).r 0).l 2).l 1).r 4).r 0).l 2).l 1).r 4).r 0).l 1).l 0).r 4).r 3).l 3).l 3).l 2).l 1).r 0).l 2).ok := by
  apply Job.checked _ 2 0x94a400
  decide +kernel

theorem check_llllllrrrllrllrrlllrlrrllrrllrrllrrllllrrl : (((((((((((((((((((((((((((((((((((((((((((curveJob false).l 0).l 2).l 1).l 2).l 0).l 1).r 0).r 1).r 3).l 1).l 3).r 4).l 0).l 3).r 4).r 1).l 0).l 1).l 3).r 2).l 2).r 4).r 0).l 2).l 1).r 4).r 0).l 2).l 1).r 4).r 0).l 1).l 0).r 4).r 3).l 3).l 3).l 2).l 1).r 0).r 2).l 4).ok := by
  apply Job.checked _ 11 0x152922529081294840402529001290a52102529080800a524498062012902486304c60900122449300c600526018c0090c6018c0098c1200c6098c1018c031801218c031801318240052231806218c031026300c4318062040400ca94a4804a429485290800930126004804a4894a4000a5244a4062052601886300c4080014a521018c131824024c049804318063008009129208c6098c1018c600406300c600486300c6004c609006304c6080c6098c1000c6018c0090c6018c0098c12002948046300c4318263040131806218c03102020061
  decide +kernel

theorem check_llllllrrrllrllrrlllrlrrllrrllrrllrrllllrrrllll : (((((((((((((((((((((((((((((((((((((((((((((((curveJob false).l 0).l 2).l 1).l 2).l 0).l 1).r 0).r 1).r 3).l 1).l 3).r 4).l 0).l 3).r 4).r 1).l 0).l 1).l 3).r 2).l 2).r 4).r 0).l 2).l 1).r 4).r 0).l 2).l 1).r 4).r 0).l 1).l 0).r 4).r 3).l 3).l 3).l 2).l 1).r 0).r 2).r 4).l 1).l 3).l 0).l 2).ok := by
  apply Job.checked _ 2 0x25244a480
  decide +kernel

theorem check_llllllrrrllrllrrlllrlrrllrrllrrllrrllllrrrlllrl : ((((((((((((((((((((((((((((((((((((((((((((((((curveJob false).l 0).l 2).l 1).l 2).l 0).l 1).r 0).r 1).r 3).l 1).l 3).r 4).l 0).l 3).r 4).r 1).l 0).l 1).l 3).r 2).l 2).r 4).r 0).l 2).l 1).r 4).r 0).l 2).l 1).r 4).r 0).l 1).l 0).r 4).r 3).l 3).l 3).l 2).l 1).r 0).r 2).r 4).l 1).l 3).l 0).r 2).l 4).ok := by
  apply Job.checked _ 9 0x25290052601126018c0098c0201294840930086300c6004c60900149806218c031009300c431826200244a4823188631026310c601881098c0310c601881018c131821318263040020126024c0098c1218c03180131804024c04980149809300243180630026304800a446300c431806204c601886300c408086304c431826204c601886300c4080c601886300c4080c6218c4018c43188009001
  decide +kernel

theorem check_llllllrrrllrllrrlllrlrrllrrllrrllrrllllrrrlllrrlll : (((((((((((((((((((((((((((((((((((((((((((((((((((curveJob false).l 0).l 2).l 1).l 2).l 0).l 1).r 0).r 1).r 3).l 1).l 3).r 4).l 0).l 3).r 4).r 1).l 0).l 1).l 3).r 2).l 2).r 4).r 0).l 2).l 1).r 4).r 0).l 2).l 1).r 4).r 0).l 1).l 0).r 4).r 3).l 3).l 3).l 2).l 1).r 0).r 2).r 4).l 1).l 3).l 0).r 2).r 4).l 1).l 0).l 4).ok := by
  apply Job.checked _ 8 0x18c0310c601881318263042031886018c43002431806218c031026310c62040031806218c4018c1310c620026310c03188600486300c431806204c6218c4080014a402
  decide +kernel

theorem check_llllllrrrllrllrrlllrlrrllrrllrrllrrllllrrrlllrrllr : (((((((((((((((((((((((((((((((((((((((((((((((((((curveJob false).l 0).l 2).l 1).l 2).l 0).l 1).r 0).r 1).r 3).l 1).l 3).r 4).l 0).l 3).r 4).r 1).l 0).l 1).l 3).r 2).l 2).r 4).r 0).l 2).l 1).r 4).r 0).l 2).l 1).r 4).r 0).l 1).l 0).r 4).r 3).l 3).l 3).l 2).l 1).r 0).r 2).r 4).l 1).l 3).l 0).r 2).r 4).l 1).l 0).r 4).ok := by
  apply Job.checked _ 13 0x18c1310c62188131826218c13102031806218c0218c0310c60102031826218c131026300c431806204003188631026310c601881018c0310c601881018c1318203182630400218c1310c62188131806218c03102000529008c601886300c4098c0310c601881098c4318813188631021010a6300c431806204c6218c4080c601886300c4098c431881004c60188631006300c431880090c620c603188631026300c43180620406300c43188631021018c4318803188630001218c4310c601886204c601886300c408006310c601880318863102031886300c4018c431881004c6218c0018c0310c60802431806218c0218c0310c601026300c431826204000a520118c03180131824318c0098c0200c6018c0098c031801218c03180131804005290088531806218c431880098c1310c601880018c0310c6018813188631020318063002630080098c0310c6200c60188631001218c418c014a402
  decide +kernel

theorem check_llllllrrrllrllrrlllrlrrllrrllrrllrrllllrrrlllrrll : ((((((((((((((((((((((((((((((((((((((((((((((((((curveJob false).l 0).l 2).l 1).l 2).l 0).l 1).r 0).r 1).r 3).l 1).l 3).r 4).l 0).l 3).r 4).r 1).l 0).l 1).l 3).r 2).l 2).r 4).r 0).l 2).l 1).r 4).r 0).l 2).l 1).r 4).r 0).l 1).l 0).r 4).r 3).l 3).l 3).l 2).l 1).r 0).r 2).r 4).l 1).l 3).l 0).r 2).r 4).l 1).l 0).ok :=
  Job.join _ 4 check_llllllrrrllrllrrlllrlrrllrrllrrllrrllllrrrlllrrlll check_llllllrrrllrllrrlllrlrrllrrllrrllrrllllrrrlllrrllr

theorem check_llllllrrrllrllrrlllrlrrllrrllrrllrrllllrrrlllrrlr : ((((((((((((((((((((((((((((((((((((((((((((((((((curveJob false).l 0).l 2).l 1).l 2).l 0).l 1).r 0).r 1).r 3).l 1).l 3).r 4).l 0).l 3).r 4).r 1).l 0).l 1).l 3).r 2).l 2).r 4).r 0).l 2).l 1).r 4).r 0).l 2).l 1).r 4).r 0).l 1).l 0).r 4).r 3).l 3).l 3).l 2).l 1).r 0).r 2).r 4).l 1).l 3).l 0).r 2).r 4).l 1).r 0).ok := by
  apply Job.checked _ 13 0x25204a4814a486310214a42949029490c920409300c6210c6018c4204204a40948426310c620409490c94808131889300863112601020325202192601026310c6010c6218c020401025204a52008126024c00a4c04980120129484094a420218c03180131806300240048949046300c9304043180631820204c93008631804098c4318843188631081018c131826304c6084003180630406300c43180620404080c93040649820218c0318013180630024018c608129098c1010c63002630406300c60048009129208204a4094902948529205292252408009480c43180449806218c0204c60188630086300c431804080094912902524005292252049029480c44a426204004982630426304c608406300c43182630401018c1318203182630400200244a482
  decide +kernel

theorem check_llllllrrrllrllrrlllrlrrllrrllrrllrrllllrrrlllrrl : (((((((((((((((((((((((((((((((((((((((((((((((((curveJob false).l 0).l 2).l 1).l 2).l 0).l 1).r 0).r 1).r 3).l 1).l 3).r 4).l 0).l 3).r 4).r 1).l 0).l 1).l 3).r 2).l 2).r 4).r 0).l 2).l 1).r 4).r 0).l 2).l 1).r 4).r 0).l 1).l 0).r 4).r 3).l 3).l 3).l 2).l 1).r 0).r 2).r 4).l 1).l 3).l 0).r 2).r 4).l 1).ok :=
  Job.join _ 0 check_llllllrrrllrllrrlllrlrrllrrllrrllrrllllrrrlllrrll check_llllllrrrllrllrrlllrlrrllrrllrrllrrllllrrrlllrrlr

theorem check_llllllrrrllrllrrlllrlrrllrrllrrllrrllllrrrlllrrrl : ((((((((((((((((((((((((((((((((((((((((((((((((((curveJob false).l 0).l 2).l 1).l 2).l 0).l 1).r 0).r 1).r 3).l 1).l 3).r 4).l 0).l 3).r 4).r 1).l 0).l 1).l 3).r 2).l 2).r 4).r 0).l 2).l 1).r 4).r 0).l 2).l 1).r 4).r 0).l 1).l 0).r 4).r 3).l 3).l 3).l 2).l 1).r 0).r 2).r 4).l 1).l 3).l 0).r 2).r 4).r 1).l 0).ok := by
  apply Job.checked _ 13 0x9481292052922520310204a4860252430026300c6004804a4894852920029480c43188620406310c031886004c6018c0090014a4093002630086300c4024c0318013182431806200244a48231826218c131026300c43180620406300c43188630401018c43188131826304002012922520225244a42620026310c43180621881018c131820318203180630024024c0310c60112909886304c4004c601886218c0310c60102031806218c131026300c43180620400098c031801318243182630080318063002630486304c60100122524114c601886300c4098c0310c601881098c4318813188631021018c0310c6200c601886310012186300529008c6218c4098c131820018c031801218c03180131824018c0310c6018813182630400318063002431886300c4098c4318810002948044
  decide +kernel

theorem check_llllllrrrllrllrrlllrlrrllrrllrrllrrllllrrrlllrrrr : ((((((((((((((((((((((((((((((((((((((((((((((((((curveJob false).l 0).l 2).l 1).l 2).l 0).l 1).r 0).r 1).r 3).l 1).l 3).r 4).l 0).l 3).r 4).r 1).l 0).l 1).l 3).r 2).l 2).r 4).r 0).l 2).l 1).r 4).r 0).l 2).l 1).r 4).r 0).l 1).l 0).r 4).r 3).l 3).l 3).l 2).l 1).r 0).r 2).r 4).l 1).l 3).l 0).r 2).r 4).r 1).r 0).ok := by
  apply Job.checked _ 12 0x948529480214a4294900949129204204a4894902948129085290a5214a420080094912920529480294852901881000891252900129484014a5200a521324800a5244a4814a42949029491292040100129024894a420318240252920126024c009926004800912208129225214a424025244a429490014a489300c4024c0310c601020025244a489490204a489490294912909881024c0310c6010c60188630081000244a482
  decide +kernel

theorem check_llllllrrrllrllrrlllrlrrllrrllrrllrrllllrrrlllrrr : (((((((((((((((((((((((((((((((((((((((((((((((((curveJob false).l 0).l 2).l 1).l 2).l 0).l 1).r 0).r 1).r 3).l 1).l 3).r 4).l 0).l 3).r 4).r 1).l 0).l 1).l 3).r 2).l 2).r 4).r 0).l 2).l 1).r 4).r 0).l 2).l 1).r 4).r 0).l 1).l 0).r 4).r 3).l 3).l 3).l 2).l 1).r 0).r 2).r 4).l 1).l 3).l 0).r 2).r 4).r 1).ok :=
  Job.join _ 0 check_llllllrrrllrllrrlllrlrrllrrllrrllrrllllrrrlllrrrl check_llllllrrrllrllrrlllrlrrllrrllrrllrrllllrrrlllrrrr

theorem check_llllllrrrllrllrrlllrlrrllrrllrrllrrllllrrrlllrr : ((((((((((((((((((((((((((((((((((((((((((((((((curveJob false).l 0).l 2).l 1).l 2).l 0).l 1).r 0).r 1).r 3).l 1).l 3).r 4).l 0).l 3).r 4).r 1).l 0).l 1).l 3).r 2).l 2).r 4).r 0).l 2).l 1).r 4).r 0).l 2).l 1).r 4).r 0).l 1).l 0).r 4).r 3).l 3).l 3).l 2).l 1).r 0).r 2).r 4).l 1).l 3).l 0).r 2).r 4).ok :=
  Job.join _ 1 check_llllllrrrllrllrrlllrlrrllrrllrrllrrllllrrrlllrrl check_llllllrrrllrllrrlllrlrrllrrllrrllrrllllrrrlllrrr

theorem check_llllllrrrllrllrrlllrlrrllrrllrrllrrllllrrrlllr : (((((((((((((((((((((((((((((((((((((((((((((((curveJob false).l 0).l 2).l 1).l 2).l 0).l 1).r 0).r 1).r 3).l 1).l 3).r 4).l 0).l 3).r 4).r 1).l 0).l 1).l 3).r 2).l 2).r 4).r 0).l 2).l 1).r 4).r 0).l 2).l 1).r 4).r 0).l 1).l 0).r 4).r 3).l 3).l 3).l 2).l 1).r 0).r 2).r 4).l 1).l 3).l 0).r 2).ok :=
  Job.join _ 4 check_llllllrrrllrllrrlllrlrrllrrllrrllrrllllrrrlllrl check_llllllrrrllrllrrlllrlrrllrrllrrllrrllllrrrlllrr

theorem check_llllllrrrllrllrrlllrlrrllrrllrrllrrllllrrrlll : ((((((((((((((((((((((((((((((((((((((((((((((curveJob false).l 0).l 2).l 1).l 2).l 0).l 1).r 0).r 1).r 3).l 1).l 3).r 4).l 0).l 3).r 4).r 1).l 0).l 1).l 3).r 2).l 2).r 4).r 0).l 2).l 1).r 4).r 0).l 2).l 1).r 4).r 0).l 1).l 0).r 4).r 3).l 3).l 3).l 2).l 1).r 0).r 2).r 4).l 1).l 3).l 0).ok :=
  Job.join _ 2 check_llllllrrrllrllrrlllrlrrllrrllrrllrrllllrrrllll check_llllllrrrllrllrrlllrlrrllrrllrrllrrllllrrrlllr

theorem check_llllllrrrllrllrrlllrlrrllrrllrrllrrllllrrrllr : ((((((((((((((((((((((((((((((((((((((((((((((curveJob false).l 0).l 2).l 1).l 2).l 0).l 1).r 0).r 1).r 3).l 1).l 3).r 4).l 0).l 3).r 4).r 1).l 0).l 1).l 3).r 2).l 2).r 4).r 0).l 2).l 1).r 4).r 0).l 2).l 1).r 4).r 0).l 1).l 0).r 4).r 3).l 3).l 3).l 2).l 1).r 0).r 2).r 4).l 1).l 3).r 0).ok := by
  apply Job.checked _ 11 0x25204a4214a4264a404081290a5243252120409485292252900020218c13252021926010204a5240a529005290a5290042001029484404a524025244a429484800a5214a48948524081290a5244a48101129490294a4014a4294a401080094a40620129225203100120529088044a482
  decide +kernel

theorem check_llllllrrrllrllrrlllrlrrllrrllrrllrrllllrrrll : (((((((((((((((((((((((((((((((((((((((((((((curveJob false).l 0).l 2).l 1).l 2).l 0).l 1).r 0).r 1).r 3).l 1).l 3).r 4).l 0).l 3).r 4).r 1).l 0).l 1).l 3).r 2).l 2).r 4).r 0).l 2).l 1).r 4).r 0).l 2).l 1).r 4).r 0).l 1).l 0).r 4).r 3).l 3).l 3).l 2).l 1).r 0).r 2).r 4).l 1).l 3).ok :=
  Job.join _ 0 check_llllllrrrllrllrrlllrlrrllrrllrrllrrllllrrrlll check_llllllrrrllrllrrlllrlrrllrrllrrllrrllllrrrllr

theorem check_llllllrrrllrllrrlllrlrrllrrllrrllrrllllrrrlr : (((((((((((((((((((((((((((((((((((((((((((((curveJob false).l 0).l 2).l 1).l 2).l 0).l 1).r 0).r 1).r 3).l 1).l 3).r 4).l 0).l 3).r 4).r 1).l 0).l 1).l 3).r 2).l 2).r 4).r 0).l 2).l 1).r 4).r 0).l 2).l 1).r 4).r 0).l 1).l 0).r 4).r 3).l 3).l 3).l 2).l 1).r 0).r 2).r 4).l 1).r 3).ok := by
  apply Job.checked _ 0 0x5
  decide +kernel

theorem check_llllllrrrllrllrrlllrlrrllrrllrrllrrllllrrrl : ((((((((((((((((((((((((((((((((((((((((((((curveJob false).l 0).l 2).l 1).l 2).l 0).l 1).r 0).r 1).r 3).l 1).l 3).r 4).l 0).l 3).r 4).r 1).l 0).l 1).l 3).r 2).l 2).r 4).r 0).l 2).l 1).r 4).r 0).l 2).l 1).r 4).r 0).l 1).l 0).r 4).r 3).l 3).l 3).l 2).l 1).r 0).r 2).r 4).l 1).ok :=
  Job.join _ 3 check_llllllrrrllrllrrlllrlrrllrrllrrllrrllllrrrll check_llllllrrrllrllrrlllrlrrllrrllrrllrrllllrrrlr

theorem check_llllllrrrllrllrrlllrlrrllrrllrrllrrllllrrrrlll : (((((((((((((((((((((((((((((((((((((((((((((((curveJob false).l 0).l 2).l 1).l 2).l 0).l 1).r 0).r 1).r 3).l 1).l 3).r 4).l 0).l 3).r 4).r 1).l 0).l 1).l 3).r 2).l 2).r 4).r 0).l 2).l 1).r 4).r 0).l 2).l 1).r 4).r 0).l 1).l 0).r 4).r 3).l 3).l 3).l 2).l 1).r 0).r 2).r 4).r 1).l 3).l 0).l 2).ok := by
  apply Job.checked _ 1 0x2524
  decide +kernel

theorem check_llllllrrrllrllrrlllrlrrllrrllrrllrrllllrrrrllrl : ((((((((((((((((((((((((((((((((((((((((((((((((curveJob false).l 0).l 2).l 1).l 2).l 0).l 1).r 0).r 1).r 3).l 1).l 3).r 4).l 0).l 3).r 4).r 1).l 0).l 1).l 3).r 2).l 2).r 4).r 0).l 2).l 1).r 4).r 0).l 2).l 1).r 4).r 0).l 1).l 0).r 4).r 3).l 3).l 3).l 2).l 1).r 0).r 2).r 4).r 1).l 3).l 0).r 2).l 4).ok := by
  apply Job.checked _ 9 0x94812908529225240812902489484c4025214a406200c62102031886218c131006310c43188620426300c4310c601886204004a520025214a420318240252920126024c0098c02002948124318804a406218c03100122446310c6204c6218c4084c601886300c4080c6018c1098c13182001001
  decide +kernel

theorem check_llllllrrrllrllrrlllrlrrllrrllrrllrrllllrrrrllrrl : (((((((((((((((((((((((((((((((((((((((((((((((((curveJob false).l 0).l 2).l 1).l 2).l 0).l 1).r 0).r 1).r 3).l 1).l 3).r 4).l 0).l 3).r 4).r 1).l 0).l 1).l 3).r 2).l 2).r 4).r 0).l 2).l 1).r 4).r 0).l 2).l 1).r 4).r 0).l 1).l 0).r 4).r 3).l 3).l 3).l 2).l 1).r 0).r 2).r 4).r 1).l 3).l 0).r 2).r 4).l 1).ok := by
  apply Job.checked _ 12 0x94a4004a489490014a429484094912920429491290a52400529225240a5244a48949001004004a520025290052922520490200252920129025240a520311294800620400091224a429225204a404025204a4204a429480c40002949129018804a42948489300c400489124c0310c62188131886218c43102131806218c0218c0310c601020025214a520081290188948129200204a5200a5204a481025244a4813248631020005290a521218c03100948129004c6010c6018800912231886300c4098c031006304c431806200c601880098c4318803188631001225241002948526080c6098c1000c6018c0090c6018c0098c1200c609886304c4098c0310c601881018c031801318240048949040
  decide +kernel

theorem check_llllllrrrllrllrrlllrlrrllrrllrrllrrllllrrrrllrrr : (((((((((((((((((((((((((((((((((((((((((((((((((curveJob false).l 0).l 2).l 1).l 2).l 0).l 1).r 0).r 1).r 3).l 1).l 3).r 4).l 0).l 3).r 4).r 1).l 0).l 1).l 3).r 2).l 2).r 4).r 0).l 2).l 1).r 4).r 0).l 2).l 1).r 4).r 0).l 1).l 0).r 4).r 3).l 3).l 3).l 2).l 1).r 0).r 2).r 4).r 1).l 3).l 0).r 2).r 4).r 1).ok := by
  apply Job.checked _ 11 0x949129205292252900409491290a521200204a489490294812908529225214a48008004489290a529204094852949020225244a4804a489480c40052921809490c00900948049481244a489490014a489490294912922524004004a4092252131029480c44a42620409480c4310c6018863008100029485290812902520090c6018c0098c0201294802649801024c031801218c031801318240048949040
  decide +kernel

theorem check_llllllrrrllrllrrlllrlrrllrrllrrllrrllllrrrrllrr : ((((((((((((((((((((((((((((((((((((((((((((((((curveJob false).l 0).l 2).l 1).l 2).l 0).l 1).r 0).r 1).r 3).l 1).l 3).r 4).l 0).l 3).r 4).r 1).l 0).l 1).l 3).r 2).l 2).r 4).r 0).l 2).l 1).r 4).r 0).l 2).l 1).r 4).r 0).l 1).l 0).r 4).r 3).l 3).l 3).l 2).l 1).r 0).r 2).r 4).r 1).l 3).l 0).r 2).r 4).ok :=
  Job.join _ 1 check_llllllrrrllrllrrlllrlrrllrrllrrllrrllllrrrrllrrl check_llllllrrrllrllrrlllrlrrllrrllrrllrrllllrrrrllrrr

theorem check_llllllrrrllrllrrlllrlrrllrrllrrllrrllllrrrrllr : (((((((((((((((((((((((((((((((((((((((((((((((curveJob false).l 0).l 2).l 1).l 2).l 0).l 1).r 0).r 1).r 3).l 1).l 3).r 4).l 0).l 3).r 4).r 1).l 0).l 1).l 3).r 2).l 2).r 4).r 0).l 2).l 1).r 4).r 0).l 2).l 1).r 4).r 0).l 1).l 0).r 4).r 3).l 3).l 3).l 2).l 1).r 0).r 2).r 4).r 1).l 3).l 0).r 2).ok :=
  Job.join _ 4 check_llllllrrrllrllrrlllrlrrllrrllrrllrrllllrrrrllrl check_llllllrrrllrllrrlllrlrrllrrllrrllrrllllrrrrllrr

theorem check_llllllrrrllrllrrlllrlrrllrrllrrllrrllllrrrrll : ((((((((((((((((((((((((((((((((((((((((((((((curveJob false).l 0).l 2).l 1).l 2).l 0).l 1).r 0).r 1).r 3).l 1).l 3).r 4).l 0).l 3).r 4).r 1).l 0).l 1).l 3).r 2).l 2).r 4).r 0).l 2).l 1).r 4).r 0).l 2).l 1).r 4).r 0).l 1).l 0).r 4).r 3).l 3).l 3).l 2).l 1).r 0).r 2).r 4).r 1).l 3).l 0).ok :=
  Job.join _ 2 check_llllllrrrllrllrrlllrlrrllrrllrrllrrllllrrrrlll check_llllllrrrllrllrrlllrlrrllrrllrrllrrllllrrrrllr

theorem check_llllllrrrllrllrrlllrlrrllrrllrrllrrllllrrrrlr : ((((((((((((((((((((((((((((((((((((((((((((((curveJob false).l 0).l 2).l 1).l 2).l 0).l 1).r 0).r 1).r 3).l 1).l 3).r 4).l 0).l 3).r 4).r 1).l 0).l 1).l 3).r 2).l 2).r 4).r 0).l 2).l 1).r 4).r 0).l 2).l 1).r 4).r 0).l 1).l 0).r 4).r 3).l 3).l 3).l 2).l 1).r 0).r 2).r 4).r 1).l 3).r 0).ok := by
  apply Job.checked _ 8 0x25244a520005290a5214a4200a5204a4814a489481292002100129225290002948529480214a42949009491292042001122
  decide +kernel

theorem check_llllllrrrllrllrrlllrlrrllrrllrrllrrllllrrrrl : (((((((((((((((((((((((((((((((((((((((((((((curveJob false).l 0).l 2).l 1).l 2).l 0).l 1).r 0).r 1).r 3).l 1).l 3).r 4).l 0).l 3).r 4).r 1).l 0).l 1).l 3).r 2).l 2).r 4).r 0).l 2).l 1).r 4).r 0).l 2).l 1).r 4).r 0).l 1).l 0).r 4).r 3).l 3).l 3).l 2).l 1).r 0).r 2).r 4).r 1).l 3).ok :=
  Job.join _ 0 check_llllllrrrllrllrrlllrlrrllrrllrrllrrllllrrrrll check_llllllrrrllrllrrlllrlrrllrrllrrllrrllllrrrrlr

theorem check_llllllrrrllrllrrlllrlrrllrrllrrllrrllllrrrrr : (((((((((((((((((((((((((((((((((((((((((((((curveJob false).l 0).l 2).l 1).l 2).l 0).l 1).r 0).r 1).r 3).l 1).l 3).r 4).l 0).l 3).r 4).r 1).l 0).l 1).l 3).r 2).l 2).r 4).r 0).l 2).l 1).r 4).r 0).l 2).l 1).r 4).r 0).l 1).l 0).r 4).r 3).l 3).l 3).l 2).l 1).r 0).r 2).r 4).r 1).r 3).ok := by
  apply Job.checked _ 0 0x5
  decide +kernel

theorem check_llllllrrrllrllrrlllrlrrllrrllrrllrrllllrrrr : ((((((((((((((((((((((((((((((((((((((((((((curveJob false).l 0).l 2).l 1).l 2).l 0).l 1).r 0).r 1).r 3).l 1).l 3).r 4).l 0).l 3).r 4).r 1).l 0).l 1).l 3).r 2).l 2).r 4).r 0).l 2).l 1).r 4).r 0).l 2).l 1).r 4).r 0).l 1).l 0).r 4).r 3).l 3).l 3).l 2).l 1).r 0).r 2).r 4).r 1).ok :=
  Job.join _ 3 check_llllllrrrllrllrrlllrlrrllrrllrrllrrllllrrrrl check_llllllrrrllrllrrlllrlrrllrrllrrllrrllllrrrrr

theorem check_llllllrrrllrllrrlllrlrrllrrllrrllrrllllrrr : (((((((((((((((((((((((((((((((((((((((((((curveJob false).l 0).l 2).l 1).l 2).l 0).l 1).r 0).r 1).r 3).l 1).l 3).r 4).l 0).l 3).r 4).r 1).l 0).l 1).l 3).r 2).l 2).r 4).r 0).l 2).l 1).r 4).r 0).l 2).l 1).r 4).r 0).l 1).l 0).r 4).r 3).l 3).l 3).l 2).l 1).r 0).r 2).r 4).ok :=
  Job.join _ 1 check_llllllrrrllrllrrlllrlrrllrrllrrllrrllllrrrl check_llllllrrrllrllrrlllrlrrllrrllrrllrrllllrrrr

theorem check_llllllrrrllrllrrlllrlrrllrrllrrllrrllllrr : ((((((((((((((((((((((((((((((((((((((((((curveJob false).l 0).l 2).l 1).l 2).l 0).l 1).r 0).r 1).r 3).l 1).l 3).r 4).l 0).l 3).r 4).r 1).l 0).l 1).l 3).r 2).l 2).r 4).r 0).l 2).l 1).r 4).r 0).l 2).l 1).r 4).r 0).l 1).l 0).r 4).r 3).l 3).l 3).l 2).l 1).r 0).r 2).ok :=
  Job.join _ 4 check_llllllrrrllrllrrlllrlrrllrrllrrllrrllllrrl check_llllllrrrllrllrrlllrlrrllrrllrrllrrllllrrr

theorem check_llllllrrrllrllrrlllrlrrllrrllrrllrrllllr : (((((((((((((((((((((((((((((((((((((((((curveJob false).l 0).l 2).l 1).l 2).l 0).l 1).r 0).r 1).r 3).l 1).l 3).r 4).l 0).l 3).r 4).r 1).l 0).l 1).l 3).r 2).l 2).r 4).r 0).l 2).l 1).r 4).r 0).l 2).l 1).r 4).r 0).l 1).l 0).r 4).r 3).l 3).l 3).l 2).l 1).r 0).ok :=
  Job.join _ 2 check_llllllrrrllrllrrlllrlrrllrrllrrllrrllllrl check_llllllrrrllrllrrlllrlrrllrrllrrllrrllllrr

theorem check_llllllrrrllrllrrlllrlrrllrrllrrllrrlllrlll : (((((((((((((((((((((((((((((((((((((((((((curveJob false).l 0).l 2).l 1).l 2).l 0).l 1).r 0).r 1).r 3).l 1).l 3).r 4).l 0).l 3).r 4).r 1).l 0).l 1).l 3).r 2).l 2).r 4).r 0).l 2).l 1).r 4).r 0).l 2).l 1).r 4).r 0).l 1).l 0).r 4).r 3).l 3).l 3).l 2).r 1).l 0).l 3).l 4).ok := by
  apply Job.checked _ 8 0x18c0310c601881318263102031886018c43002431886018c430026300c60048031806218c431820098c43180620406310c03188600486310c031886004c6018c0090012a422
  decide +kernel

theorem check_llllllrrrllrllrrlllrlrrllrrllrrllrrlllrllrl : ((((((((((((((((((((((((((((((((((((((((((((curveJob false).l 0).l 2).l 1).l 2).l 0).l 1).r 0).r 1).r 3).l 1).l 3).r 4).l 0).l 3).r 4).r 1).l 0).l 1).l 3).r 2).l 2).r 4).r 0).l 2).l 1).r 4).r 0).l 2).l 1).r 4).r 0).l 1).l 0).r 4).r 3).l 3).l 3).l 2).r 1).l 0).l 3).r 4).l 2).ok := by
  apply Job.checked _ 1 0x2521
  decide +kernel

theorem check_llllllrrrllrllrrlllrlrrllrrllrrllrrlllrllrrl : (((((((((((((((((((((((((((((((((((((((((((((curveJob false).l 0).l 2).l 1).l 2).l 0).l 1).r 0).r 1).r 3).l 1).l 3).r 4).l 0).l 3).r 4).r 1).l 0).l 1).l 3).r 2).l 2).r 4).r 0).l 2).l 1).r 4).r 0).l 2).l 1).r 4).r 0).l 1).l 0).r 4).r 3).l 3).l 3).l 2).r 1).l 0).l 3).r 4).r 2).l 1).ok := by
  apply Job.checked _ 13 0x25244a4294840049806218c0310004a409480294812900489300c6004c60100149826218c4018c0310c620024488c60188630086300c431804098c1310c6218810012602524300293012600486300c6004c601009490c032486004c6018c0090c6018c0098c120026300c43188031826218c13100122524118c0310c6010c621886304c4004c621886300c4310200052231886018c430026300c600486300c6004c601006304c6080c6080c6018c0090c6018c0098c020029110a6310c031886004c6018c0090c6018c0098c1200c621806310c0098c031801218c0318013182400529088c6218c1018c031006310c6204c60188009060
  decide +kernel

theorem check_llllllrrrllrllrrlllrlrrllrrllrrllrrlllrllrrr : (((((((((((((((((((((((((((((((((((((((((((((curveJob false).l 0).l 2).l 1).l 2).l 0).l 1).r 0).r 1).r 3).l 1).l 3).r 4).l 0).l 3).r 4).r 1).l 0).l 1).l 3).r 2).l 2).r 4).r 0).l 2).l 1).r 4).r 0).l 2).l 1).r 4).r 0).l 1).l 0).r 4).r 3).l 3).l 3).l 2).r 1).l 0).l 3).r 4).r 2).r 1).ok := by
  apply Job.checked _ 11 0x94912920529225240812922520490294912901881001290188630089300c431804098c1310c6098810012948009481290100948129080c6218c408029480c4318804a406218c400489118c0310c6010c6018863008131826218c131020005260252430029300c600486300c6004c601009490c031886004c6018c0090c6018c0098c0200244a48231806218c031026310c620406304c43180620006300c431806204c6218c4080c609886300c40002948046300c431806204c6218c408080
  decide +kernel

theorem check_llllllrrrllrllrrlllrlrrllrrllrrllrrlllrllrr : ((((((((((((((((((((((((((((((((((((((((((((curveJob false).l 0).l 2).l 1).l 2).l 0).l 1).r 0).r 1).r 3).l 1).l 3).r 4).l 0).l 3).r 4).r 1).l 0).l 1).l 3).r 2).l 2).r 4).r 0).l 2).l 1).r 4).r 0).l 2).l 1).r 4).r 0).l 1).l 0).r 4).r 3).l 3).l 3).l 2).r 1).l 0).l 3).r 4).r 2).ok :=
  Job.join _ 1 check_llllllrrrllrllrrlllrlrrllrrllrrllrrlllrllrrl check_llllllrrrllrllrrlllrlrrllrrllrrllrrlllrllrrr

theorem check_llllllrrrllrllrrlllrlrrllrrllrrllrrlllrllr : (((((((((((((((((((((((((((((((((((((((((((curveJob false).l 0).l 2).l 1).l 2).l 0).l 1).r 0).r 1).r 3).l 1).l 3).r 4).l 0).l 3).r 4).r 1).l 0).l 1).l 3).r 2).l 2).r 4).r 0).l 2).l 1).r 4).r 0).l 2).l 1).r 4).r 0).l 1).l 0).r 4).r 3).l 3).l 3).l 2).r 1).l 0).l 3).r 4).ok :=
  Job.join _ 2 check_llllllrrrllrllrrlllrlrrllrrllrrllrrlllrllrl check_llllllrrrllrllrrlllrlrrllrrllrrllrrlllrllrr

theorem check_llllllrrrllrllrrlllrlrrllrrllrrllrrlllrll : ((((((((((((((((((((((((((((((((((((((((((curveJob false).l 0).l 2).l 1).l 2).l 0).l 1).r 0).r 1).r 3).l 1).l 3).r 4).l 0).l 3).r 4).r 1).l 0).l 1).l 3).r 2).l 2).r 4).r 0).l 2).l 1).r 4).r 0).l 2).l 1).r 4).r 0).l 1).l 0).r 4).r 3).l 3).l 3).l 2).r 1).l 0).l 3).ok :=
  Job.join _ 4 check_llllllrrrllrllrrlllrlrrllrrllrrllrrlllrlll check_llllllrrrllrllrrlllrlrrllrrllrrllrrlllrllr

theorem check_llllllrrrllrllrrlllrlrrllrrllrrllrrlllrlr : ((((((((((((((((((((((((((((((((((((((((((curveJob false).l 0).l 2).l 1).l 2).l 0).l 1).r 0).r 1).r 3).l 1).l 3).r 4).l 0).l 3).r 4).r 1).l 0).l 1).l 3).r 2).l 2).r 4).r 0).l 2).l 1).r 4).r 0).l 2).l 1).r 4).r 0).l 1).l 0).r 4).r 3).l 3).l 3).l 2).r 1).l 0).r 3).ok := by
  apply Job.checked _ 0 0x5
  decide +kernel

theorem check_llllllrrrllrllrrlllrlrrllrrllrrllrrlllrl : (((((((((((((((((((((((((((((((((((((((((curveJob false).l 0).l 2).l 1).l 2).l 0).l 1).r 0).r 1).r 3).l 1).l 3).r 4).l 0).l 3).r 4).r 1).l 0).l 1).l 3).r 2).l 2).r 4).r 0).l 2).l 1).r 4).r 0).l 2).l 1).r 4).r 0).l 1).l 0).r 4).r 3).l 3).l 3).l 2).r 1).l 0).ok :=
  Job.join _ 3 check_llllllrrrllrllrrlllrlrrllrrllrrllrrlllrll check_llllllrrrllrllrrlllrlrrllrrllrrllrrlllrlr

theorem check_llllllrrrllrllrrlllrlrrllrrllrrllrrlllrrl : ((((((((((((((((((((((((((((((((((((((((((curveJob false).l 0).l 2).l 1).l 2).l 0).l 1).r 0).r 1).r 3).l 1).l 3).r 4).l 0).l 3).r 4).r 1).l 0).l 1).l 3).r 2).l 2).r 4).r 0).l 2).l 1).r 4).r 0).l 2).l 1).r 4).r 0).l 1).l 0).r 4).r 3).l 3).l 3).l 2).r 1).r 0).l 2).ok := by
  apply Job.checked _ 1 0x2524
  decide +kernel

theorem check_llllllrrrllrllrrlllrlrrllrrllrrllrrlllrrrl : (((((((((((((((((((((((((((((((((((((((((((curveJob false).l 0).l 2).l 1).l 2).l 0).l 1).r 0).r 1).r 3).l 1).l 3).r 4).l 0).l 3).r 4).r 1).l 0).l 1).l 3).r 2).l 2).r 4).r 0).l 2).l 1).r 4).r 0).l 2).l 1).r 4).r 0).l 1).l 0).r 4).r 3).l 3).l 3).l 2).r 1).r 0).r 2).l 4).ok := by
  apply Job.checked _ 10 0x54a4094902948529205292252408009481292012901886300c400129484064a401224c04980131804005290188631009300c4318800912200ca94912902524005292252049029491292012922524084004a5200a52432481018c03180131804024c0498014980930024318063002630080098c0310c6200c601886310012252410061
  decide +kernel

theorem check_llllllrrrllrllrrlllrlrrllrrllrrllrrlllrrrr : (((((((((((((((((((((((((((((((((((((((((((curveJob false).l 0).l 2).l 1).l 2).l 0).l 1).r 0).r 1).r 3).l 1).l 3).r 4).l 0).l 3).r 4).r 1).l 0).l 1).l 3).r 2).l 2).r 4).r 0).l 2).l 1).r 4).r 0).l 2).l 1).r 4).r 0).l 1).l 0).r 4).r 3).l 3).l 3).l 2).r 1).r 0).r 2).r 4).ok := by
  apply Job.checked _ 15 0x1529025240a5214a4804a48948081025244a52000529225240a5244a409204004a42949129204094912922524005292252402529001292102000529025290040948129205292252408009485290252408129225244a4800a520311290188100024488032a5244a429490014a489491292002949129205292252049021001290a521225292052949024025244a409484014a40948429485294802100129225204a404025204a4044a5200a5202002402520125214a4894a480081290a5244a524004044a4294a401025214a4204a4094902002529005290252408129225240a5244a406204000a5214a4204a406224c0310004a5200a5214a42002521310c601880004804a4020a5214a4204a48948529200204a489490294912901881018c1310c60988100129225240a5244a4814a489480c408009480c43180449806218c0204c621886310c4080012252410061
  decide +kernel

theorem check_llllllrrrllrllrrlllrlrrllrrllrrllrrlllrrr : ((((((((((((((((((((((((((((((((((((((((((curveJob false).l 0).l 2).l 1).l 2).l 0).l 1).r 0).r 1).r 3).l 1).l 3).r 4).l 0).l 3).r 4).r 1).l 0).l 1).l 3).r 2).l 2).r 4).r 0).l 2).l 1).r 4).r 0).l 2).l 1).r 4).r 0).l 1).l 0).r 4).r 3).l 3).l 3).l 2).r 1).r 0).r 2).ok :=
  Job.join _ 4 check_llllllrrrllrllrrlllrlrrllrrllrrllrrlllrrrl check_llllllrrrllrllrrlllrlrrllrrllrrllrrlllrrrr

theorem check_llllllrrrllrllrrlllrlrrllrrllrrllrrlllrr : (((((((((((((((((((((((((((((((((((((((((curveJob false).l 0).l 2).l 1).l 2).l 0).l 1).r 0).r 1).r 3).l 1).l 3).r 4).l 0).l 3).r 4).r 1).l 0).l 1).l 3).r 2).l 2).r 4).r 0).l 2).l 1).r 4).r 0).l 2).l 1).r 4).r 0).l 1).l 0).r 4).r 3).l 3).l 3).l 2).r 1).r 0).ok :=
  Job.join _ 2 check_llllllrrrllrllrrlllrlrrllrrllrrllrrlllrrl check_llllllrrrllrllrrlllrlrrllrrllrrllrrlllrrr

theorem check_llllllrrrllrllrrlllrlrrllrrllrrllrrlllr : ((((((((((((((((((((((((((((((((((((((((curveJob false).l 0).l 2).l 1).l 2).l 0).l 1).r 0).r 1).r 3).l 1).l 3).r 4).l 0).l 3).r 4).r 1).l 0).l 1).l 3).r 2).l 2).r 4).r 0).l 2).l 1).r 4).r 0).l 2).l 1).r 4).r 0).l 1).l 0).r 4).r 3).l 3).l 3).l 2).r 1).ok :=
  Job.join _ 0 check_llllllrrrllrllrrlllrlrrllrrllrrllrrlllrl check_llllllrrrllrllrrlllrlrrllrrllrrllrrlllrr

theorem check_llllllrrrllrllrrlllrlrrllrrllrrllrrllrlll : ((((((((((((((((((((((((((((((((((((((((((curveJob false).l 0).l 2).l 1).l 2).l 0).l 1).r 0).r 1).r 3).l 1).l 3).r 4).l 0).l 3).r 4).r 1).l 0).l 1).l 3).r 2).l 2).r 4).r 0).l 2).l 1).r 4).r 0).l 2).l 1).r 4).r 0).l 1).l 0).r 4).r 3).l 3).l 3).r 2).l 2).l 1).l 4).ok := by
  apply Job.checked _ 14 0x8404a8405043182630406300c600406300c6004c80190008086304c6218c4080c60190041020318063002640101010224202820d080a1010a101200c6098c1019004040802101420212106542026304c6218c4080c8019000a101200c6018c00a101010c6098c4318810210142024018c03180142020205080a083121014202402101411044202820483089080a080
  decide +kernel

theorem check_llllllrrrllrllrrlllrlrrllrrllrrllrrllrllrl : (((((((((((((((((((((((((((((((((((((((((((curveJob false).l 0).l 2).l 1).l 2).l 0).l 1).r 0).r 1).r 3).l 1).l 3).r 4).l 0).l 3).r 4).r 1).l 0).l 1).l 3).r 2).l 2).r 4).r 0).l 2).l 1).r 4).r 0).l 2).l 1).r 4).r 0).l 1).l 0).r 4).r 3).l 3).l 3).r 2).l 2).l 1).r 4).l 0).ok := by
  apply Job.checked _ 9 0x20a840504411080a088205082208840504085080a0282210141021420282210109062
  decide +kernel

theorem check_llllllrrrllrllrrlllrlrrllrrllrrllrrllrllrrllll : (((((((((((((((((((((((((((((((((((((((((((((((curveJob false).l 0).l 2).l 1).l 2).l 0).l 1).r 0).r 1).r 3).l 1).l 3).r 4).l 0).l 3).r 4).r 1).l 0).l 1).l 3).r 2).l 2).r 4).r 0).l 2).l 1).r 4).r 0).l 2).l 1).r 4).r 0).l 1).l 0).r 4).r 3).l 3).l 3).r 2).l 2).l 1).r 4).r 0).l 2).l 1).l 3).l 4).ok := by
  apply Job.checked _ 11 0x210808108090c630406304c6218c408086310c6304013188631026304c4318262040031806218c031026301043200820404020c6080c6098c141881018c6080c640024318c10210041081000c60a0c441881018c031106018813200822104080040a1084040840480420284040418906304c60010042024401082208840504085080a0282210141021420282210109040
  decide +kernel

theorem check_llllllrrrllrllrrlllrlrrllrrllrrllrrllrllrrlllrlll : ((((((((((((((((((((((((((((((((((((((((((((((((((curveJob false).l 0).l 2).l 1).l 2).l 0).l 1).r 0).r 1).r 3).l 1).l 3).r 4).l 0).l 3).r 4).r 1).l 0).l 1).l 3).r 2).l 2).r 4).r 0).l 2).l 1).r 4).r 0).l 2).l 1).r 4).r 0).l 1).l 0).r 4).r 3).l 3).l 3).r 2).l 2).l 1).r 4).r 0).l 2).l 1).l 3).r 4).l 0).l 2).l 1).ok := by
  apply Job.checked _ 15 0x841108080a84208042100205080a101420240210142101200242a1014210101108021042210809028420043200809108220a1204004202842020218c13200808088405044202820404420284048840508284042a00822100090084010042024420080210120481180684208442100221082010802024420884048102100411080208120062420282208822101411040a1014110442088204204202542100220c0310c6018c1004084050442081020c042020401080a0242210809108020284048042028201080a088405040902342028220831210141004
  decide +kernel

theorem check_llllllrrrllrllrrlllrlrrllrrllrrllrrllrllrrlllrllr : ((((((((((((((((((((((((((((((((((((((((((((((((((curveJob false).l 0).l 2).l 1).l 2).l 0).l 1).r 0).r 1).r 3).l 1).l 3).r 4).l 0).l 3).r 4).r 1).l 0).l 1).l 3).r 2).l 2).r 4).r 0).l 2).l 1).r 4).r 0).l 2).l 1).r 4).r 0).l 1).l 0).r 4).r 3).l 3).l 3).r 2).l 2).l 1).r 4).r 0).l 2).l 1).l 3).r 4).l 0).l 2).r 1).ok := by
  apply Job.checked _ 15 0x15084048840504018c630400421080900131826310c62040640508098c120024298c808106020c0090c6218c4098c431881098c43188131886310213188631026310c620420000c6218c4098c0310c601881018c0310c609881318082210141020011080202830106004883110620506220c408506218c0220c4318040a1042a0814202821020018c4418813188831026310c62040031826221014100640500410202046010d080210142101220c80910840486320012010842004021014108100108221004110442028020810110310d080a10131806218c031026304c608408404064010820500218c13182042020401080a101091080a08408908081080a08841024420282208822101411040a101411044208820428405042044042088094c6098c431881018c031108200c60200820406310c8200c6219040050822020218c6080c6220c031020320080208840504080c6098c1018c131820021010102342008221004102840483121014050809004
  decide +kernel

theorem check_llllllrrrllrllrrlllrlrrllrrllrrllrrllrllrrlllrll : (((((((((((((((((((((((((((((((((((((((((((((((((curveJob false).l 0).l 2).l 1).l 2).l 0).l 1).r 0).r 1).r 3).l 1).l 3).r 4).l 0).l 3).r 4).r 1).l 0).l 1).l 3).r 2).l 2).r 4).r 0).l 2).l 1).r 4).r 0).l 2).l 1).r 4).r 0).l 1).l 0).r 4).r 3).l 3).l 3).r 2).l 2).l 1).r 4).r 0).l 2).l 1).l 3).r 4).l 0).l 2).ok :=
  Job.join _ 1 check_llllllrrrllrllrrlllrlrrllrrllrrllrrllrllrrlllrlll check_llllllrrrllrllrrlllrlrrllrrllrrllrrllrllrrlllrllr

theorem check_llllllrrrllrllrrlllrlrrllrrllrrllrrllrllrrlllrlr : (((((((((((((((((((((((((((((((((((((((((((((((((curveJob false).l 0).l 2).l 1).l 2).l 0).l 1).r 0).r 1).r 3).l 1).l 3).r 4).l 0).l 3).r 4).r 1).l 0).l 1).l 3).r 2).l 2).r 4).r 0).l 2).l 1).r 4).r 0).l 2).l 1).r 4).r 0).l 1).l 0).r 4).r 3).l 3).l 3).r 2).l 2).l 1).r 4).r 0).l 2).l 1).l 3).r 4).l 0).r 2).ok := by
  apply Job.checked _ 2 0x840504
  decide +kernel

theorem check_llllllrrrllrllrrlllrlrrllrrllrrllrrllrllrrlllrl : ((((((((((((((((((((((((((((((((((((((((((((((((curveJob false).l 0).l 2).l 1).l 2).l 0).l 1).r 0).r 1).r 3).l 1).l 3).r 4).l 0).l 3).r 4).r 1).l 0).l 1).l 3).r 2).l 2).r 4).r 0).l 2).l 1).r 4).r 0).l 2).l 1).r 4).r 0).l 1).l 0).r 4).r 3).l 3).l 3).r 2).l 2).l 1).r 4).r 0).l 2).l 1).l 3).r 4).l 0).ok :=
  Job.join _ 2 check_llllllrrrllrllrrlllrlrrllrrllrrllrrllrllrrlllrll check_llllllrrrllrllrrlllrlrrllrrllrrllrrllrllrrlllrlr

theorem check_llllllrrrllrllrrlllrlrrllrrllrrllrrllrllrrlllrr : ((((((((((((((((((((((((((((((((((((((((((((((((curveJob false).l 0).l 2).l 1).l 2).l 0).l 1).r 0).r 1).r 3).l 1).l 3).r 4).l 0).l 3).r 4).r 1).l 0).l 1).l 3).r 2).l 2).r 4).r 0).l 2).l 1).r 4).r 0).l 2).l 1).r 4).r 0).l 1).l 0).r 4).r 3).l 3).l 3).r 2).l 2).l 1).r 4).r 0).l 2).l 1).l 3).r 4).r 0).ok := by
  apply Job.checked _ 9 0x2108081080a1080808431828404263050820508221040a10809020021014188841028300c6084c6304063182009008420244180840028404c6019010808008880
  decide +kernel

theorem check_llllllrrrllrllrrlllrlrrllrrllrrllrrllrllrrlllr : (((((((((((((((((((((((((((((((((((((((((((((((curveJob false).l 0).l 2).l 1).l 2).l 0).l 1).r 0).r 1).r 3).l 1).l 3).r 4).l 0).l 3).r 4).r 1).l 0).l 1).l 3).r 2).l 2).r 4).r 0).l 2).l 1).r 4).r 0).l 2).l 1).r 4).r 0).l 1).l 0).r 4).r 3).l 3).l 3).r 2).l 2).l 1).r 4).r 0).l 2).l 1).l 3).r 4).ok :=
  Job.join _ 0 check_llllllrrrllrllrrlllrlrrllrrllrrllrrllrllrrlllrl check_llllllrrrllrllrrlllrlrrllrrllrrllrrllrllrrlllrr

theorem check_llllllrrrllrllrrlllrlrrllrrllrrllrrllrllrrlll : ((((((((((((((((((((((((((((((((((((((((((((((curveJob false).l 0).l 2).l 1).l 2).l 0).l 1).r 0).r 1).r 3).l 1).l 3).r 4).l 0).l 3).r 4).r 1).l 0).l 1).l 3).r 2).l 2).r 4).r 0).l 2).l 1).r 4).r 0).l 2).l 1).r 4).r 0).l 1).l 0).r 4).r 3).l 3).l 3).r 2).l 2).l 1).r 4).r 0).l 2).l 1).l 3).ok :=
  Job.join _ 4 check_llllllrrrllrllrrlllrlrrllrrllrrllrrllrllrrllll check_llllllrrrllrllrrlllrlrrllrrllrrllrrllrllrrlllr

theorem check_llllllrrrllrllrrlllrlrrllrrllrrllrrllrllrrllr : ((((((((((((((((((((((((((((((((((((((((((((((curveJob false).l 0).l 2).l 1).l 2).l 0).l 1).r 0).r 1).r 3).l 1).l 3).r 4).l 0).l 3).r 4).r 1).l 0).l 1).l 3).r 2).l 2).r 4).r 0).l 2).l 1).r 4).r 0).l 2).l 1).r 4).r 0).l 1).l 0).r 4).r 3).l 3).l 3).r 2).l 2).l 1).r 4).r 0).l 2).l 1).r 3).ok := by
  apply Job.checked _ 0 0x5
  decide +kernel

theorem check_llllllrrrllrllrrlllrlrrllrrllrrllrrllrllrrll : (((((((((((((((((((((((((((((((((((((((((((((curveJob false).l 0).l 2).l 1).l 2).l 0).l 1).r 0).r 1).r 3).l 1).l 3).r 4).l 0).l 3).r 4).r 1).l 0).l 1).l 3).r 2).l 2).r 4).r 0).l 2).l 1).r 4).r 0).l 2).l 1).r 4).r 0).l 1).l 0).r 4).r 3).l 3).l 3).r 2).l 2).l 1).r 4).r 0).l 2).l 1).ok :=
  Job.join _ 3 check_llllllrrrllrllrrlllrlrrllrrllrrllrrllrllrrlll check_llllllrrrllrllrrlllrlrrllrrllrrllrrllrllrrllr

theorem check_llllllrrrllrllrrlllrlrrllrrllrrllrrllrllrrlrll : (((((((((((((((((((((((((((((((((((((((((((((((curveJob false).l 0).l 2).l 1).l 2).l 0).l 1).r 0).r 1).r 3).l 1).l 3).r 4).l 0).l 3).r 4).r 1).l 0).l 1).l 3).r 2).l 2).r 4).r 0).l 2).l 1).r 4).r 0).l 2).l 1).r 4).r 0).l 1).l 0).r 4).r 3).l 3).l 3).r 2).l 2).l 1).r 4).r 0).l 2).r 1).l 3).l 4).ok := by
  apply Job.checked _ 12 0x21080910822101080c630406318c020086310c6204c630406300863182031804080c6218c4018c0310c601880090063182031826310c620404298c431881318c1018c1218c6080c60102031806218c031026300c4318062040418028318c1018c1410204202640101010624202531806218c031026300c43180620406300c432008200c602008204084050400d0820cc601886300c4098c0310c60208102101411080a08102101004c802086411000a008405014202409040
  decide +kernel

theorem check_llllllrrrllrllrrlllrlrrllrrllrrllrrllrllrrlrlrllll : (((((((((((((((((((((((((((((((((((((((((((((((((((curveJob false).l 0).l 2).l 1).l 2).l 0).l 1).r 0).r 1).r 3).l 1).l 3).r 4).l 0).l 3).r 4).r 1).l 0).l 1).l 3).r 2).l 2).r 4).r 0).l 2).l 1).r 4).r 0).l 2).l 1).r 4).r 0).l 1).l 0).r 4).r 3).l 3).l 3).r 2).l 2).l 1).r 4).r 0).l 2).r 1).l 3).r 4).l 0).l 2).l 1).l 4).ok := by
  apply Job.checked _ 11 0x15080a101218c131886310203188631026304c8204003180630026305080800431826310c620406300c431806204c82190041020018c4300c6218c4005080a1012008110cc802088401040a10120d080a0884042840480
  decide +kernel

theorem check_llllllrrrllrllrrlllrlrrllrrllrrllrrllrllrrlrlrlllr : (((((((((((((((((((((((((((((((((((((((((((((((((((curveJob false).l 0).l 2).l 1).l 2).l 0).l 1).r 0).r 1).r 3).l 1).l 3).r 4).l 0).l 3).r 4).r 1).l 0).l 1).l 3).r 2).l 2).r 4).r 0).l 2).l 1).r 4).r 0).l 2).l 1).r 4).r 0).l 1).l 0).r 4).r 3).l 3).l 3).r 2).l 2).l 1).r 4).r 0).l 2).r 1).l 3).r 4).l 0).l 2).l 1).r 4).ok := by
  apply Job.checked _ 17 0x1508404884050142024018c6080c63040131826310c620406304c6218c408024298c6010c630081318c608006304c60808631886310203182630404080c6018c0218c03180131824018c03180431806300263048009065318c0218c601026304c6218c4080c6098c1010c6098c431881018c13182020406310c6204c6218c03102031806218c031026300c4318062040020c2010d080210131826304263110601881320c0218c43188100400418c1018c608108090c840406400810104818d08094a542088098c431880318863100131406280203180630026304043188631006310c620026280c500406300c6005080808110c6331886310063180141006300c4320082010821023420280a101200c6098c10a10102008405080848442025294c6218c4018c431480098c129420018c03180129420218c43148031806218a4004a50a08031806400280102318cc80208640104098c131820420800a10141083121014100840504411080a08120440
  decide +kernel

theorem check_llllllrrrllrllrrlllrlrrllrrllrrllrrllrllrrlrlrlll : ((((((((((((((((((((((((((((((((((((((((((((((((((curveJob false).l 0).l 2).l 1).l 2).l 0).l 1).r 0).r 1).r 3).l 1).l 3).r 4).l 0).l 3).r 4).r 1).l 0).l 1).l 3).r 2).l 2).r 4).r 0).l 2).l 1).r 4).r 0).l 2).l 1).r 4).r 0).l 1).l 0).r 4).r 3).l 3).l 3).r 2).l 2).l 1).r 4).r 0).l 2).r 1).l 3).r 4).l 0).l 2).l 1).ok :=
  Job.join _ 4 check_llllllrrrllrllrrlllrlrrllrrllrrllrrllrllrrlrlrllll check_llllllrrrllrllrrlllrlrrllrrllrrllrrllrllrrlrlrlllr

theorem check_llllllrrrllrllrrlllrlrrllrrllrrllrrllrllrrlrlrllrl : (((((((((((((((((((((((((((((((((((((((((((((((((((curveJob false).l 0).l 2).l 1).l 2).l 0).l 1).r 0).r 1).r 3).l 1).l 3).r 4).l 0).l 3).r 4).r 1).l 0).l 1).l 3).r 2).l 2).r 4).r 0).l 2).l 1).r 4).r 0).l 2).l 1).r 4).r 0).l 1).l 0).r 4).r 3).l 3).l 3).r 2).l 2).l 1).r 4).r 0).l 2).r 1).l 3).r 4).l 0).l 2).r 1).l 4).ok := by
  apply Job.checked _ 10 0x5420284042840486304c6218c4080c6018c0090c6218c4018c431880098c031801200c6098c431881018c1318203182630400018c031801318063002020443318c1018c1318200210141083318060200822101411040a101411044208820420
  decide +kernel

theorem check_llllllrrrllrllrrlllrlrrllrrllrrllrrllrllrrlrlrllrr : (((((((((((((((((((((((((((((((((((((((((((((((((((curveJob false).l 0).l 2).l 1).l 2).l 0).l 1).r 0).r 1).r 3).l 1).l 3).r 4).l 0).l 3).r 4).r 1).l 0).l 1).l 3).r 2).l 2).r 4).r 0).l 2).l 1).r 4).r 0).l 2).l 1).r 4).r 0).l 1).l 0).r 4).r 3).l 3).l 3).r 2).l 2).l 1).r 4).r 0).l 2).r 1).l 3).r 4).l 0).l 2).r 1).r 4).ok := by
  apply Job.checked _ 15 0x5318c1018c13188631020218c6080c6098c431881010253188631820098c6010c6300813188631026310c620420018c13182131826310203182631026304c62040020ca840104318c0218c601026318203182630404318c1018c13182020406300c6010c6018c0200c6018c0218c6004c6090012086100cc6220c4098c6010c6218c4004c601886310c4098c4310c6218810800342088094a6300c621801318063002431406280263008031886018c430026300c600486280c5004c60100131406218a429420094a12840018cc6218c031026310c60188101900410c6020082040331806218c031026310c82040840504010a54202840486310c031886004c6018c0090c5018a0098c1200c621806310c620026300c600486280c5004c60900110c66300c431806204c6018863010408066305004202142024018c43182031886410213200821900410204202020440
  decide +kernel

theorem check_llllllrrrllrllrrlllrlrrllrrllrrllrrllrllrrlrlrllr : ((((((((((((((((((((((((((((((((((((((((((((((((((curveJob false).l 0).l 2).l 1).l 2).l 0).l 1).r 0).r 1).r 3).l 1).l 3).r 4).l 0).l 3).r 4).r 1).l 0).l 1).l 3).r 2).l 2).r 4).r 0).l 2).l 1).r 4).r 0).l 2).l 1).r 4).r 0).l 1).l 0).r 4).r 3).l 3).l 3).r 2).l 2).l 1).r 4).r 0).l 2).r 1).l 3).r 4).l 0).l 2).r 1).ok :=
  Job.join _ 4 check_llllllrrrllrllrrlllrlrrllrrllrrllrrllrllrrlrlrllrl check_llllllrrrllrllrrlllrlrrllrrllrrllrrllrllrrlrlrllrr

theorem check_llllllrrrllrllrrlllrlrrllrrllrrllrrllrllrrlrlrll : (((((((((((((((((((((((((((((((((((((((((((((((((curveJob false).l 0).l 2).l 1).l 2).l 0).l 1).r 0).r 1).r 3).l 1).l 3).r 4).l 0).l 3).r 4).r 1).l 0).l 1).l 3).r 2).l 2).r 4).r 0).l 2).l 1).r 4).r 0).l 2).l 1).r 4).r 0).l 1).l 0).r 4).r 3).l 3).l 3).r 2).l 2).l 1).r 4).r 0).l 2).r 1).l 3).r 4).l 0).l 2).ok :=
  Job.join _ 1 check_llllllrrrllrllrrlllrlrrllrrllrrllrrllrllrrlrlrlll check_llllllrrrllrllrrlllrlrrllrrllrrllrrllrllrrlrlrllr

theorem check_llllllrrrllrllrrlllrlrrllrrllrrllrrllrllrrlrlrlr : (((((((((((((((((((((((((((((((((((((((((((((((((curveJob false).l 0).l 2).l 1).l 2).l 0).l 1).r 0).r 1).r 3).l 1).l 3).r 4).l 0).l 3).r 4).r 1).l 0).l 1).l 3).r 2).l 2).r 4).r 0).l 2).l 1).r 4).r 0).l 2).l 1).r 4).r 0).l 1).l 0).r 4).r 3).l 3).l 3).r 2).l 2).l 1).r 4).r 0).l 2).r 1).l 3).r 4).l 0).r 2).ok := by
  apply Job.checked _ 3 0x84050142024
  decide +kernel

theorem check_llllllrrrllrllrrlllrlrrllrrllrrllrrllrllrrlrlrl : ((((((((((((((((((((((((((((((((((((((((((((((((curveJob false).l 0).l 2).l 1).l 2).l 0).l 1).r 0).r 1).r 3).l 1).l 3).r 4).l 0).l 3).r 4).r 1).l 0).l 1).l 3).r 2).l 2).r 4).r 0).l 2).l 1).r 4).r 0).l 2).l 1).r 4).r 0).l 1).l 0).r 4).r 3).l 3).l 3).r 2).l 2).l 1).r 4).r 0).l 2).r 1).l 3).r 4).l 0).ok :=
  Job.join _ 2 check_llllllrrrllrllrrlllrlrrllrrllrrllrrllrllrrlrlrll check_llllllrrrllrllrrlllrlrrllrrllrrllrrllrllrrlrlrlr

end StatePeaks.Proof.PlanarProof.NearRangeTree
