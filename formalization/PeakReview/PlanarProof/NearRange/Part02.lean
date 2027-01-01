module

public import PeakReview.PlanarProof.CurveCheck

/-!
NearRange enclosure, leaves 9420 through 13941 of 45992.
Each natural literal stores five-bit instructions in preorder, low bits first.
A branch consumes both children. Each terminal requires its exact leaf check.
-/

@[expose] public section

namespace StatePeaks.Proof.PlanarProof.NearRangeTree
open StatePeaks.Proof.CorrectionProof

set_option maxHeartbeats 12000000
set_option maxRecDepth 16384

theorem check_llllllrrrllrllrllrrlrrllrrrlrrrrllrrlrllrrrrlrrrr : ((((((((((((((((((((((((((((((((((((((((((((((((((curveJob false).l 0).l 2).l 1).l 2).l 0).l 1).r 0).r 1).r 3).l 1).l 3).r 4).l 0).l 3).r 4).l 1).l 0).r 2).r 4).l 2).r 0).r 1).l 2).l 3).r 4).r 0).r 1).l 2).r 4).r 0).r 1).r 3).l 3).l 0).r 1).r 1).l 3).r 4).l 3).l 2).r 0).r 4).r 2).r 1).l 0).r 4).r 2).r 1).r 0).ok := by
  apply Job.checked _ 13 0x18c4318813180631086310c630480080c6218c4098c431881318c1218c609020004c6018c608086300c630404098c131826310c6204003182630406300c431806204043182631804318c020406310c6204c601886300c40808102520118c6080c6098c1010c6098c1018c131820018c031801200c630406304c608086310c6200c6218c4004c6018c0090014a402218c0318c1010c6018c608081318c1018c6090c6218c408006310c6204c601886300c408086318043182630406310c6204003188631026304c6084c6098c10800408129008c630406304c608086310c6200c6218c4004c6018c009006318c4080c6098c1010c6218c4018c431880098c0318012002948044081290a5240a5243188102521311260988131886218c431020018c43188131826310203182631026304c6204003182630406304c6080040252431880318063108131826218c431006304c6200c62102031886300c4098c0310c601880098c43188031886300c408406310c6200c6218c4004800912949002
  decide +kernel

theorem check_llllllrrrllrllrllrrlrrllrrrlrrrrllrrlrllrrrrr : ((((((((((((((((((((((((((((((((((((((((((((((curveJob false).l 0).l 2).l 1).l 2).l 0).l 1).r 0).r 1).r 3).l 1).l 3).r 4).l 0).l 3).r 4).l 1).l 0).r 2).r 4).l 2).r 0).r 1).l 2).l 3).r 4).r 0).r 1).l 2).r 4).r 0).r 1).r 3).l 3).l 0).r 1).r 1).l 3).r 4).l 3).l 2).r 0).r 4).r 2).r 1).r 0).ok := by
  apply Job.checked _ 12 0x18c04a521010c6018c608081318c101926090c6218c408009490c620529098c40a5244a4814a4863102100089118c4318813182630486300c601020318863102631820318c1010c63040631820204044a48208129219290102949129204c94848949129204010252432520205290a5214a4200a5204a4814a4863102100129224c0310094a4003180620024488c9484893012601029484c631020498093002431826310c620406300c600481025214a42431826304804980930086300c60100122524104044a482
  decide +kernel

theorem check_llllllrrrllrllrllrrlrrllrrrlrrrrllrrlrlrll : (((((((((((((((((((((((((((((((((((((((((((curveJob false).l 0).l 2).l 1).l 2).l 0).l 1).r 0).r 1).r 3).l 1).l 3).r 4).l 0).l 3).r 4).l 1).l 0).r 2).r 4).l 2).r 0).r 1).l 2).l 3).r 4).r 0).r 1).l 2).r 4).r 0).r 1).r 3).l 3).l 0).r 1).r 1).l 3).r 4).l 3).r 2).l 2).l 4).ok := by
  apply Job.checked _ 13 0x840508098c1320864102042088080c60a1010200431826411082040840408405042050820c48411010210141108204864050802080420204202440108210a10890822020
  decide +kernel

theorem check_llllllrrrllrllrllrrlrrllrrrlrrrrllrrlrlrlr : (((((((((((((((((((((((((((((((((((((((((((curveJob false).l 0).l 2).l 1).l 2).l 0).l 1).r 0).r 1).r 3).l 1).l 3).r 4).l 0).l 3).r 4).l 1).l 0).r 2).r 4).l 2).r 0).r 1).l 2).l 3).r 4).r 0).r 1).l 2).r 4).r 0).r 1).r 3).l 3).l 0).r 1).r 1).l 3).r 4).l 3).r 2).l 2).r 4).ok := by
  apply Job.checked _ 17 0x840101420244202840108004884010142100221080102042100221040a1080810840408410244202842020204040210142028404084110800508420240210820024421012210042001420280900840100420014202422104420080a10120108020284048408048405044202142024021044208841020420204208840424420084010402101021014048142020221044210020108410814202841108200084050422108001044200820420420280a10120108020284110800408404080210142021210220210042004418c1019082010840081318c0218c141008420204202408008300c8098c10010601888301040a101410002210801108221080900842000420244200820400420084200402101411080a081010224202822088411040a10141104080884200442104021014202840480201080a108080884202042008091080a024021014100840504411080a0812010822108400802210801108020884010408108221010900840504010a1089080a08822104410284050428420
  decide +kernel

theorem check_llllllrrrllrllrllrrlrrllrrrlrrrrllrrlrlrl : ((((((((((((((((((((((((((((((((((((((((((curveJob false).l 0).l 2).l 1).l 2).l 0).l 1).r 0).r 1).r 3).l 1).l 3).r 4).l 0).l 3).r 4).l 1).l 0).r 2).r 4).l 2).r 0).r 1).l 2).l 3).r 4).r 0).r 1).l 2).r 4).r 0).r 1).r 3).l 3).l 0).r 1).r 1).l 3).r 4).l 3).r 2).l 2).ok :=
  Job.join _ 4 check_llllllrrrllrllrllrrlrrllrrrlrrrrllrrlrlrll check_llllllrrrllrllrllrrlrrllrrrlrrrrllrrlrlrlr

theorem check_llllllrrrllrllrllrrlrrllrrrlrrrrllrrlrlrr : ((((((((((((((((((((((((((((((((((((((((((curveJob false).l 0).l 2).l 1).l 2).l 0).l 1).r 0).r 1).r 3).l 1).l 3).r 4).l 0).l 3).r 4).l 1).l 0).r 2).r 4).l 2).r 0).r 1).l 2).l 3).r 4).r 0).r 1).l 2).r 4).r 0).r 1).r 3).l 3).l 0).r 1).r 1).l 3).r 4).l 3).r 2).r 2).ok := by
  apply Job.checked _ 1 0x2104
  decide +kernel

theorem check_llllllrrrllrllrllrrlrrllrrrlrrrrllrrlrlr : (((((((((((((((((((((((((((((((((((((((((curveJob false).l 0).l 2).l 1).l 2).l 0).l 1).r 0).r 1).r 3).l 1).l 3).r 4).l 0).l 3).r 4).l 1).l 0).r 2).r 4).l 2).r 0).r 1).l 2).l 3).r 4).r 0).r 1).l 2).r 4).r 0).r 1).r 3).l 3).l 0).r 1).r 1).l 3).r 4).l 3).r 2).ok :=
  Job.join _ 2 check_llllllrrrllrllrllrrlrrllrrrlrrrrllrrlrlrl check_llllllrrrllrllrllrrlrrllrrrlrrrrllrrlrlrr

theorem check_llllllrrrllrllrllrrlrrllrrrlrrrrllrrlrr : ((((((((((((((((((((((((((((((((((((((((curveJob false).l 0).l 2).l 1).l 2).l 0).l 1).r 0).r 1).r 3).l 1).l 3).r 4).l 0).l 3).r 4).l 1).l 0).r 2).r 4).l 2).r 0).r 1).l 2).l 3).r 4).r 0).r 1).l 2).r 4).r 0).r 1).r 3).l 3).l 0).r 1).r 1).l 3).r 4).r 3).ok := by
  apply Job.checked _ 0 0x5
  decide +kernel

theorem check_llllllrrrllrllrllrrlrrllrrrlrrrrllrrr : ((((((((((((((((((((((((((((((((((((((curveJob false).l 0).l 2).l 1).l 2).l 0).l 1).r 0).r 1).r 3).l 1).l 3).r 4).l 0).l 3).r 4).l 1).l 0).r 2).r 4).l 2).r 0).r 1).l 2).l 3).r 4).r 0).r 1).l 2).r 4).r 0).r 1).r 3).l 3).l 0).r 1).r 1).r 3).ok := by
  apply Job.checked _ 0 0x5
  decide +kernel

theorem check_llllllrrrllrllrllrrlrrllrrrlrrrrlr : (((((((((((((((((((((((((((((((((((curveJob false).l 0).l 2).l 1).l 2).l 0).l 1).r 0).r 1).r 3).l 1).l 3).r 4).l 0).l 3).r 4).l 1).l 0).r 2).r 4).l 2).r 0).r 1).l 2).l 3).r 4).r 0).r 1).l 2).r 4).r 0).r 1).r 3).l 3).r 0).ok := by
  apply Job.checked _ 15 0x5318c601006304c6218c408086310c6204c6218c409400098c03180431885084c6098c431881018c1318c0218c601020218c6200c631804010a1080c63040631820218c431885080253188631026300c630404318063182020406310c6204c630406300863182031804080833180631086304c6210c630086300c4200050840428406304c63008631804080c6218c4098c03180431806300810110841101318283110620406300c6085080a080018c13182032008080884188032008200c60200428422125204a4204a48949029480c449806204004a52002520310c60988001421118c0310c60188031806218c03100031806218c03100508480318c1018c431881218c6010c6218c4090a00140120cc63008631026310c6204c6204a0018c031884318c0204c630081318c0218c431881218c0318840940021401
  decide +kernel

theorem check_llllllrrrllrllrllrrlrrllrrrlrrrrr : ((((((((((((((((((((((((((((((((((curveJob false).l 0).l 2).l 1).l 2).l 0).l 1).r 0).r 1).r 3).l 1).l 3).r 4).l 0).l 3).r 4).l 1).l 0).r 2).r 4).l 2).r 0).r 1).l 2).l 3).r 4).r 0).r 1).l 2).r 4).r 0).r 1).r 3).r 3).ok := by
  apply Job.checked _ 0 0x5
  decide +kernel

theorem check_llllllrrrllrllrllrrlrrllrrrr : (((((((((((((((((((((((((((((curveJob false).l 0).l 2).l 1).l 2).l 0).l 1).r 0).r 1).r 3).l 1).l 3).r 4).l 0).l 3).r 4).l 1).l 0).r 2).r 4).l 2).r 0).r 1).l 2).l 3).r 4).r 0).r 1).r 2).ok := by
  apply Job.checked _ 4 0x84110441104
  decide +kernel

theorem check_llllllrrrllrllrllrrlrrlr : (((((((((((((((((((((((((curveJob false).l 0).l 2).l 1).l 2).l 0).l 1).r 0).r 1).r 3).l 1).l 3).r 4).l 0).l 3).r 4).l 1).l 0).r 2).r 4).l 2).r 0).r 1).l 2).r 3).ok := by
  apply Job.checked _ 0 0x5
  decide +kernel

theorem check_llllllrrrllrllrllrrlrrr : ((((((((((((((((((((((((curveJob false).l 0).l 2).l 1).l 2).l 0).l 1).r 0).r 1).r 3).l 1).l 3).r 4).l 0).l 3).r 4).l 1).l 0).r 2).r 4).l 2).r 0).r 1).r 2).ok := by
  apply Job.checked _ 1 0x2104
  decide +kernel

theorem check_llllllrrrllrllrllrrr : (((((((((((((((((((((curveJob false).l 0).l 2).l 1).l 2).l 0).l 1).r 0).r 1).r 3).l 1).l 3).r 4).l 0).l 3).r 4).l 1).l 0).r 2).r 4).r 2).ok := by
  apply Job.checked _ 0 0x5
  decide +kernel

theorem check_llllllrrrllrllrlrlll : (((((((((((((((((((((curveJob false).l 0).l 2).l 1).l 2).l 0).l 1).r 0).r 1).r 3).l 1).l 3).r 4).l 0).l 3).r 4).l 1).r 0).l 0).l 3).l 1).ok := by
  apply Job.checked _ 10 0x842004421040210420126018263182049801218c44982631004318c0204c621886310c4018c431026310c408005108c6218c031006300c4098c0310c6018803180620404
  decide +kernel

theorem check_llllllrrrllrllrlrllrl : ((((((((((((((((((((((curveJob false).l 0).l 2).l 1).l 2).l 0).l 1).r 0).r 1).r 3).l 1).l 3).r 4).l 0).l 3).r 4).l 1).r 0).l 0).l 3).r 1).l 4).ok := by
  apply Job.checked _ 14 0x542086304c601824318c4018c0098c131886080c60048042086404c80900142086310c131806098203188630026300203182630406300c102104080c60982630501018c040500010484110408046310c6218c4000c601886310064102042008204c60202802088080824a42948429485290840949129205292252031021025244a4044a489480c4005290a5204a481024c031089484c431886200204a429480c1024c0310c600406304c60808101442
  decide +kernel

theorem check_llllllrrrllrllrlrllrrll : ((((((((((((((((((((((((curveJob false).l 0).l 2).l 1).l 2).l 0).l 1).r 0).r 1).r 3).l 1).l 3).r 4).l 0).l 3).r 4).l 1).r 0).l 0).l 3).r 1).r 4).l 0).l 2).ok := by
  apply Job.checked _ 9 0x949129480014a42948429491292052922524084004a4894a4000a5214a4814a489490294912920420011294800631029490c620529225240a5244a481080094a4004a5200052901889484c4018c03102020529088a2
  decide +kernel

theorem check_llllllrrrllrllrlrllrrlrlll : (((((((((((((((((((((((((((curveJob false).l 0).l 2).l 1).l 2).l 0).l 1).r 0).r 1).r 3).l 1).l 3).r 4).l 0).l 3).r 4).l 1).r 0).l 0).l 3).r 1).r 4).l 0).r 2).l 2).l 2).l 4).ok := by
  apply Job.checked _ 14 0x2108011082010802088210c63048631804318c0218c408006304c6098c12002531826310c62040631804318c008086304c6098c1200c6218c101026300c43188031806218c4004c6018c0090c60188631026310c620406304c60808100cc609886304c609003318c1018c0218c031026304c6080c6010c60188100406304c6090c63040630486300c60902031886310c62040131806218c031006300c4098c030426310c60188131806204c602021000c609900404064010120c8242104018c600101218c0305014208041001
  decide +kernel

theorem check_llllllrrrllrllrlrllrrlrllr : (((((((((((((((((((((((((((curveJob false).l 0).l 2).l 1).l 2).l 0).l 1).r 0).r 1).r 3).l 1).l 3).r 4).l 0).l 3).r 4).l 1).r 0).l 0).l 3).r 1).r 4).l 0).r 2).l 2).l 2).r 4).ok := by
  apply Job.checked _ 14 0x18c1318c1200c63040131826098c1318c0200c62040442104018c031801318c1018c0090c6098c6200c630081018c131826304c120026304c6080c6098c4098c6010c630081000c630486310c1318c0218c408001200c6098c1218c6200c6004c631824018c608024004484110802080318c1018c608026300c1318063040631020218c4318c1004c63008631804098c431881318c0218c601021000c6098c1098c431881018c0310c60188131806218c031020010c6098c0304863180431881318c0218c4098c601020018c4318863102031806218c031006300c408081018c0304c60182431826304c601824018c4318262008631820318040802220108020c80908841108021082008031888098c4318860810101001
  decide +kernel

theorem check_llllllrrrllrllrlrllrrlrll : ((((((((((((((((((((((((((curveJob false).l 0).l 2).l 1).l 2).l 0).l 1).r 0).r 1).r 3).l 1).l 3).r 4).l 0).l 3).r 4).l 1).r 0).l 0).l 3).r 1).r 4).l 0).r 2).l 2).l 2).ok :=
  Job.join _ 4 check_llllllrrrllrllrlrllrrlrlll check_llllllrrrllrllrlrllrrlrllr

theorem check_llllllrrrllrllrlrllrrlrlr : ((((((((((((((((((((((((((curveJob false).l 0).l 2).l 1).l 2).l 0).l 1).r 0).r 1).r 3).l 1).l 3).r 4).l 0).l 3).r 4).l 1).r 0).l 0).l 3).r 1).r 4).l 0).r 2).l 2).r 2).ok := by
  apply Job.checked _ 2 0x540104
  decide +kernel

theorem check_llllllrrrllrllrlrllrrlrl : (((((((((((((((((((((((((curveJob false).l 0).l 2).l 1).l 2).l 0).l 1).r 0).r 1).r 3).l 1).l 3).r 4).l 0).l 3).r 4).l 1).r 0).l 0).l 3).r 1).r 4).l 0).r 2).l 2).ok :=
  Job.join _ 2 check_llllllrrrllrllrlrllrrlrll check_llllllrrrllrllrlrllrrlrlr

theorem check_llllllrrrllrllrlrllrrlrr : (((((((((((((((((((((((((curveJob false).l 0).l 2).l 1).l 2).l 0).l 1).r 0).r 1).r 3).l 1).l 3).r 4).l 0).l 3).r 4).l 1).r 0).l 0).l 3).r 1).r 4).l 0).r 2).r 2).ok := by
  apply Job.checked _ 0 0x5
  decide +kernel

theorem check_llllllrrrllrllrlrllrrlr : ((((((((((((((((((((((((curveJob false).l 0).l 2).l 1).l 2).l 0).l 1).r 0).r 1).r 3).l 1).l 3).r 4).l 0).l 3).r 4).l 1).r 0).l 0).l 3).r 1).r 4).l 0).r 2).ok :=
  Job.join _ 2 check_llllllrrrllrllrlrllrrlrl check_llllllrrrllrllrlrllrrlrr

theorem check_llllllrrrllrllrlrllrrl : (((((((((((((((((((((((curveJob false).l 0).l 2).l 1).l 2).l 0).l 1).r 0).r 1).r 3).l 1).l 3).r 4).l 0).l 3).r 4).l 1).r 0).l 0).l 3).r 1).r 4).l 0).ok :=
  Job.join _ 2 check_llllllrrrllrllrlrllrrll check_llllllrrrllrllrlrllrrlr

theorem check_llllllrrrllrllrlrllrrr : (((((((((((((((((((((((curveJob false).l 0).l 2).l 1).l 2).l 0).l 1).r 0).r 1).r 3).l 1).l 3).r 4).l 0).l 3).r 4).l 1).r 0).l 0).l 3).r 1).r 4).r 0).ok := by
  apply Job.checked _ 7 0x6304c6098c130480318c4004c630486300c1318c1018c009006304c6098c120024
  decide +kernel

theorem check_llllllrrrllrllrlrllrr : ((((((((((((((((((((((curveJob false).l 0).l 2).l 1).l 2).l 0).l 1).r 0).r 1).r 3).l 1).l 3).r 4).l 0).l 3).r 4).l 1).r 0).l 0).l 3).r 1).r 4).ok :=
  Job.join _ 0 check_llllllrrrllrllrlrllrrl check_llllllrrrllrllrlrllrrr

theorem check_llllllrrrllrllrlrllr : (((((((((((((((((((((curveJob false).l 0).l 2).l 1).l 2).l 0).l 1).r 0).r 1).r 3).l 1).l 3).r 4).l 0).l 3).r 4).l 1).r 0).l 0).l 3).r 1).ok :=
  Job.join _ 4 check_llllllrrrllrllrlrllrl check_llllllrrrllrllrlrllrr

theorem check_llllllrrrllrllrlrll : ((((((((((((((((((((curveJob false).l 0).l 2).l 1).l 2).l 0).l 1).r 0).r 1).r 3).l 1).l 3).r 4).l 0).l 3).r 4).l 1).r 0).l 0).l 3).ok :=
  Job.join _ 1 check_llllllrrrllrllrlrlll check_llllllrrrllrllrlrllr

theorem check_llllllrrrllrllrlrlr : ((((((((((((((((((((curveJob false).l 0).l 2).l 1).l 2).l 0).l 1).r 0).r 1).r 3).l 1).l 3).r 4).l 0).l 3).r 4).l 1).r 0).l 0).r 3).ok := by
  apply Job.checked _ 0 0x5
  decide +kernel

theorem check_llllllrrrllrllrlrl : (((((((((((((((((((curveJob false).l 0).l 2).l 1).l 2).l 0).l 1).r 0).r 1).r 3).l 1).l 3).r 4).l 0).l 3).r 4).l 1).r 0).l 0).ok :=
  Job.join _ 3 check_llllllrrrllrllrlrll check_llllllrrrllrllrlrlr

theorem check_llllllrrrllrllrlrr : (((((((((((((((((((curveJob false).l 0).l 2).l 1).l 2).l 0).l 1).r 0).r 1).r 3).l 1).l 3).r 4).l 0).l 3).r 4).l 1).r 0).r 0).ok := by
  apply Job.checked _ 7 0x24c44a4060a4c030480498c90900132426304863182049801318c4018c009006304c6098c120024
  decide +kernel

theorem check_llllllrrrllrllrlr : ((((((((((((((((((curveJob false).l 0).l 2).l 1).l 2).l 0).l 1).r 0).r 1).r 3).l 1).l 3).r 4).l 0).l 3).r 4).l 1).r 0).ok :=
  Job.join _ 0 check_llllllrrrllrllrlrl check_llllllrrrllrllrlrr

theorem check_llllllrrrllrllrrlllll : ((((((((((((((((((((((curveJob false).l 0).l 2).l 1).l 2).l 0).l 1).r 0).r 1).r 3).l 1).l 3).r 4).l 0).l 3).r 4).r 1).l 0).l 1).l 3).l 2).l 0).ok := by
  apply Job.checked _ 14 0x14c60988630086300c431026300c4310c609881018c4300c62180131824018c0310c4318062188131826218c13102031886018c430026304800a446304c431806204c6098c108086304c431806200c6018863102131806218c03102031886018c43002400ca6300c431806204c6098c1000c6018c0090c6018c0098c1200c601886300c4098c131820018c031801218c03180131824004a9008c601886300c4098c131821010c609886300c4018c1310a509880098c031801200612940231826218c131026304c43182620406300c43180620404
  decide +kernel

theorem check_llllllrrrllrllrrllllrl : (((((((((((((((((((((((curveJob false).l 0).l 2).l 1).l 2).l 0).l 1).r 0).r 1).r 3).l 1).l 3).r 4).l 0).l 3).r 4).r 1).l 0).l 1).l 3).l 2).r 0).l 2).ok := by
  apply Job.checked _ 1 0x2524
  decide +kernel

theorem check_llllllrrrllrllrrllllrrl : ((((((((((((((((((((((((curveJob false).l 0).l 2).l 1).l 2).l 0).l 1).r 0).r 1).r 3).l 1).l 3).r 4).l 0).l 3).r 4).r 1).l 0).l 1).l 3).l 2).r 0).r 2).l 4).ok := by
  apply Job.checked _ 9 0x9481244a42620129018894a400310214982621886304c43102031806218c031026304c608006300c6004804a5200a52131006304c40252049801318243182630480098c4300c60188122446300c431806204c6098c1000c6018c009001
  decide +kernel

theorem check_llllllrrrllrllrrllllrrrll : ((((((((((((((((((((((((((curveJob false).l 0).l 2).l 1).l 2).l 0).l 1).r 0).r 1).r 3).l 1).l 3).r 4).l 0).l 3).r 4).r 1).l 0).l 1).l 3).l 2).r 0).r 2).r 4).l 1).l 0).ok := by
  apply Job.checked _ 12 0x25214a4204a5200a5214a42000129480294852908009481292052922524080014a40948409300c4025214a520080c601880091222a52049801318243182630080318063002630486304c6010013188631006310c6200241a52410129025240a5244a481025244a4062052909889484c40000949129024814a409225244a4800812901886304c4098c0310c601881000294a40149806200c6018804a426218c031006300c400489114c609886304c4098c1310c609881018c1310c609881018c131821318263040020c01498063042630406300c600486300c6004c601006304c6084c6080c6018c0090c6018c0098c0200244a482
  decide +kernel

theorem check_llllllrrrllrllrrllllrrrlr : ((((((((((((((((((((((((((curveJob false).l 0).l 2).l 1).l 2).l 0).l 1).r 0).r 1).r 3).l 1).l 3).r 4).l 0).l 3).r 4).r 1).l 0).l 1).l 3).l 2).r 0).r 2).r 4).l 1).r 0).ok := by
  apply Job.checked _ 11 0x25214a524081290a529204044a4294a401025290052902521080094852908129480294a401000804a4024a5240a5244a409480810252920529225204a4040808948129085290a529004204a42948529080294a4014a40949021001290a521225204a404025214a4204a5200a5214a4200002402520105290a524025244a48102520491292252400529018894a4003102002529005290a529004004a42948529080044a42922520310094852909126018800a524300c62180120129008244a482
  decide +kernel

theorem check_llllllrrrllrllrrllllrrrl : (((((((((((((((((((((((((curveJob false).l 0).l 2).l 1).l 2).l 0).l 1).r 0).r 1).r 3).l 1).l 3).r 4).l 0).l 3).r 4).r 1).l 0).l 1).l 3).l 2).r 0).r 2).r 4).l 1).ok :=
  Job.join _ 0 check_llllllrrrllrllrrllllrrrll check_llllllrrrllrllrrllllrrrlr

theorem check_llllllrrrllrllrrllllrrrr : (((((((((((((((((((((((((curveJob false).l 0).l 2).l 1).l 2).l 0).l 1).r 0).r 1).r 3).l 1).l 3).r 4).l 0).l 3).r 4).r 1).l 0).l 1).l 3).l 2).r 0).r 2).r 4).r 1).ok := by
  apply Job.checked _ 13 0x949129480014a4294840948529080804a4294840948529080894a4814a489490204a4294a481010014a520089290a521025214a4204a40949020025244a429484004a42949029491290248100024489290a521025214a520080094a4014a4294840022529001290a5210012902521025214a406200014a48631009480c43188009009480494912920129024894812408529024894912920409485290812901884080a948529480204a406218c0310004a4294840630486304c6010014a406218c4018c431880090691002948529480204a409480243180630026300804a42948409480c1024c031801218c031801318040048949040
  decide +kernel

theorem check_llllllrrrllrllrrllllrrr : ((((((((((((((((((((((((curveJob false).l 0).l 2).l 1).l 2).l 0).l 1).r 0).r 1).r 3).l 1).l 3).r 4).l 0).l 3).r 4).r 1).l 0).l 1).l 3).l 2).r 0).r 2).r 4).ok :=
  Job.join _ 1 check_llllllrrrllrllrrllllrrrl check_llllllrrrllrllrrllllrrrr

theorem check_llllllrrrllrllrrllllrr : (((((((((((((((((((((((curveJob false).l 0).l 2).l 1).l 2).l 0).l 1).r 0).r 1).r 3).l 1).l 3).r 4).l 0).l 3).r 4).r 1).l 0).l 1).l 3).l 2).r 0).r 2).ok :=
  Job.join _ 4 check_llllllrrrllrllrrllllrrl check_llllllrrrllrllrrllllrrr

theorem check_llllllrrrllrllrrllllr : ((((((((((((((((((((((curveJob false).l 0).l 2).l 1).l 2).l 0).l 1).r 0).r 1).r 3).l 1).l 3).r 4).l 0).l 3).r 4).r 1).l 0).l 1).l 3).l 2).r 0).ok :=
  Job.join _ 2 check_llllllrrrllrllrrllllrl check_llllllrrrllrllrrllllrr

theorem check_llllllrrrllrllrrllll : (((((((((((((((((((((curveJob false).l 0).l 2).l 1).l 2).l 0).l 1).r 0).r 1).r 3).l 1).l 3).r 4).l 0).l 3).r 4).r 1).l 0).l 1).l 3).l 2).ok :=
  Job.join _ 0 check_llllllrrrllrllrrlllll check_llllllrrrllrllrrllllr

theorem check_llllllrrrllrllrrlllrll : (((((((((((((((((((((((curveJob false).l 0).l 2).l 1).l 2).l 0).l 1).r 0).r 1).r 3).l 1).l 3).r 4).l 0).l 3).r 4).r 1).l 0).l 1).l 3).r 2).l 2).l 4).ok := by
  apply Job.checked _ 11 0x20c6018263040640408021014108630100410c60200820500098c14202040108091004202822081089080a0884042442020
  decide +kernel

theorem check_llllllrrrllrllrrlllrlrl : ((((((((((((((((((((((((curveJob false).l 0).l 2).l 1).l 2).l 0).l 1).r 0).r 1).r 3).l 1).l 3).r 4).l 0).l 3).r 4).r 1).l 0).l 1).l 3).r 2).l 2).r 4).l 0).ok := by
  apply Job.checked _ 5 0x84050442028220814202822081
  decide +kernel

theorem check_llllllrrrllrllrrlllrlrrlll : (((((((((((((((((((((((((((curveJob false).l 0).l 2).l 1).l 2).l 0).l 1).r 0).r 1).r 3).l 1).l 3).r 4).l 0).l 3).r 4).r 1).l 0).l 1).l 3).r 2).l 2).r 4).r 0).l 2).l 1).l 4).ok := by
  apply Job.checked _ 13 0x2101420243182630406304c608006300c600486310c031886004c609006304c6080c6098c1000c6018c0090c621806310c0098c120026310c6204c621904084c6020864010408006300c431806204c60188630104081080a080214c6218c4018c431880098c031801218c4300c62180131824018c1318203182630400318063002431886018c4300263048008cc630026304c608006400c800483319000a00840486401044010822081080c601886300c409900410c802081021044040408908220284042840480
  decide +kernel

theorem check_llllllrrrllrllrrlllrlrrllrl : ((((((((((((((((((((((((((((curveJob false).l 0).l 2).l 1).l 2).l 0).l 1).r 0).r 1).r 3).l 1).l 3).r 4).l 0).l 3).r 4).r 1).l 0).l 1).l 3).r 2).l 2).r 4).r 0).l 2).l 1).r 4).l 0).ok := by
  apply Job.checked _ 15 0x210142028214c6018c0098c0218c131006300c6004c6010c601880098c432080318864100102063298c0318013180431806200c6018c0098c0218c03100131826304284050400103184c6098c0098c131820018c142020018c13182031820320280002412104405080850809006305004202442024401080a0884102820488404a6300c6004c6010c601880318063002630086304c4004c8019000a101200c6098c1018c10210101103194c609886304c4098c0310c601881018c0310c6020810210141006400c8005080910022063089080a080420280a0884050409022
  decide +kernel

theorem check_llllllrrrllrllrrlllrlrrllrrllll : ((((((((((((((((((((((((((((((((curveJob false).l 0).l 2).l 1).l 2).l 0).l 1).r 0).r 1).r 3).l 1).l 3).r 4).l 0).l 3).r 4).r 1).l 0).l 1).l 3).r 2).l 2).r 4).r 0).l 2).l 1).r 4).r 0).l 2).l 1).l 4).l 0).ok := by
  apply Job.checked _ 8 0x2101410c609886300c4018c1310c609880098c4300c621801018c4300c6218013200640020218c13182431826200c6098c0218c03100131886018c43002031886018c4300264010101022
  decide +kernel

theorem check_llllllrrrllrllrrlllrlrrllrrlllr : ((((((((((((((((((((((((((((((((curveJob false).l 0).l 2).l 1).l 2).l 0).l 1).r 0).r 1).r 3).l 1).l 3).r 4).l 0).l 3).r 4).r 1).l 0).l 1).l 3).r 2).l 2).r 4).r 0).l 2).l 1).r 4).r 0).l 2).l 1).l 4).r 0).ok := by
  apply Job.checked _ 13 0x531806218c031026300c43180620406300c431806204c601886300c408006300c431806204c601886300c4080c601886300c4098c0310c60188100023318263188100cc6218c4098c131881018c1318213182630420010a542028404284048948526080c6080c6018c0090c6018c0098c0200c6098c1018c600406300c600486300c6004c60900110c66300c43180620466300c431806204c6098c108080294c6218c4018c431880098c031801218c43188031886310013180630024018c431880318863100131806300243188631006310c620026304c60808008c6831826304c608002198c43188131806218c0310013188631026304c62040022101410a53182630406304c608006300c600486300c6004c609006304c6080c6098c1000c6018c0090c6018c0098c120023198c4318813188631020188c601886300c4098c43188101001
  decide +kernel

theorem check_llllllrrrllrllrrlllrlrrllrrlll : (((((((((((((((((((((((((((((((curveJob false).l 0).l 2).l 1).l 2).l 0).l 1).r 0).r 1).r 3).l 1).l 3).r 4).l 0).l 3).r 4).r 1).l 0).l 1).l 3).r 2).l 2).r 4).r 0).l 2).l 1).r 4).r 0).l 2).l 1).l 4).ok :=
  Job.join _ 0 check_llllllrrrllrllrrlllrlrrllrrllll check_llllllrrrllrllrrlllrlrrllrrlllr

theorem check_llllllrrrllrllrrlllrlrrllrrllrllll : (((((((((((((((((((((((((((((((((((curveJob false).l 0).l 2).l 1).l 2).l 0).l 1).r 0).r 1).r 3).l 1).l 3).r 4).l 0).l 3).r 4).r 1).l 0).l 1).l 3).r 2).l 2).r 4).r 0).l 2).l 1).r 4).r 0).l 2).l 1).r 4).l 0).l 2).l 1).l 4).ok := by
  apply Job.checked _ 8 0x6310c6200c6218c4004c6018c0090c6018c0098c1200c6218c4018c0310c620026300c600486300c6004c6090013188631026300c4018c4318813180620020
  decide +kernel

theorem check_llllllrrrllrllrrlllrlrrllrrllrlllrl : ((((((((((((((((((((((((((((((((((((curveJob false).l 0).l 2).l 1).l 2).l 0).l 1).r 0).r 1).r 3).l 1).l 3).r 4).l 0).l 3).r 4).r 1).l 0).l 1).l 3).r 2).l 2).r 4).r 0).l 2).l 1).r 4).r 0).l 2).l 1).r 4).l 0).l 2).l 1).r 4).l 0).ok := by
  apply Job.checked _ 7 0x18c0310c4318062188131806218c03102031806218c0310203180621886300c431026300c43182620406300c0310c60180620401
  decide +kernel

theorem check_llllllrrrllrllrrlllrlrrllrrllrlllrr : ((((((((((((((((((((((((((((((((((((curveJob false).l 0).l 2).l 1).l 2).l 0).l 1).r 0).r 1).r 3).l 1).l 3).r 4).l 0).l 3).r 4).r 1).l 0).l 1).l 3).r 2).l 2).r 4).r 0).l 2).l 1).r 4).r 0).l 2).l 1).r 4).l 0).l 2).l 1).r 4).r 0).ok := by
  apply Job.checked _ 17 0x14a5298c1310c6200c6218c1018c03100131886018c43002431886018c430026280c5004803182630486300c4018c1318243180620026310c03188629001218c0310c60988129405214a1080014a42218c6331826218c131026304c43182620406304c431826204c609886304c40800331826218c131026300c43180620406300c43182620404318063002630486304c601006300c6004c6090c6098c120026300c43188031826218c400480294a53182630086300c4018c1318243180620026310c5200c6218a400486304c431826204a509420014a0118c13182431806200c6018c0098c0218c0310013188629006310c5200243142521405284a1080a50082318c66300c431806218c0204c601886300c4018c03108031806218c0218c0310c601880098c1310c60988031826218c131000004c600cc340c66304c431826200c501886280c4084c5218a4094a429481080c601886300c4098c0310c60188100c86300c431806204c6218c4080c601886300c4098c431881004c60188630006300c43180009001
  decide +kernel

theorem check_llllllrrrllrllrrlllrlrrllrrllrlllr : (((((((((((((((((((((((((((((((((((curveJob false).l 0).l 2).l 1).l 2).l 0).l 1).r 0).r 1).r 3).l 1).l 3).r 4).l 0).l 3).r 4).r 1).l 0).l 1).l 3).r 2).l 2).r 4).r 0).l 2).l 1).r 4).r 0).l 2).l 1).r 4).l 0).l 2).l 1).r 4).ok :=
  Job.join _ 0 check_llllllrrrllrllrrlllrlrrllrrllrlllrl check_llllllrrrllrllrrlllrlrrllrrllrlllrr

theorem check_llllllrrrllrllrrlllrlrrllrrllrlll : ((((((((((((((((((((((((((((((((((curveJob false).l 0).l 2).l 1).l 2).l 0).l 1).r 0).r 1).r 3).l 1).l 3).r 4).l 0).l 3).r 4).r 1).l 0).l 1).l 3).r 2).l 2).r 4).r 0).l 2).l 1).r 4).r 0).l 2).l 1).r 4).l 0).l 2).l 1).ok :=
  Job.join _ 4 check_llllllrrrllrllrrlllrlrrllrrllrllll check_llllllrrrllrllrrlllrlrrllrrllrlllr

theorem check_llllllrrrllrllrrlllrlrrllrrllrllr : ((((((((((((((((((((((((((((((((((curveJob false).l 0).l 2).l 1).l 2).l 0).l 1).r 0).r 1).r 3).l 1).l 3).r 4).l 0).l 3).r 4).r 1).l 0).l 1).l 3).r 2).l 2).r 4).r 0).l 2).l 1).r 4).r 0).l 2).l 1).r 4).l 0).l 2).r 1).ok := by
  apply Job.checked _ 17 0x14a549806218c0218c0310c601026300c43182620406310c031886004c6018c009006300c431806204c6098c1080c621806310c0090c621806310c0098c0314012002318cc601886300c4098c0310c60188100d2231826218c131026300c43180620406300c4318062040431826218c131026300c43180620406300c43180620406310c6200c6218c400480294a6300c431806204c6098c1080c621806310c0090c621806310c0098a031401200c601886300c4098c131881018c4300c621801218c4300c621801314062802400463198c0310c6018863008131806218c0310c6010201a521118c1310c60988131806218c03102031806218c031020218c1310c601880318863040031826218c031006310c6204013188631006310c620024004c6098c1098c131820018c031801218c03180131824018c13182131826304003180630024318063002630480090c6218c0018c0310c600026300c600486300c43180620406300c4310c601886204c601886300c4080c601886300c408026304c6010c6018803188631026300c400480
  decide +kernel

theorem check_llllllrrrllrllrrlllrlrrllrrllrll : (((((((((((((((((((((((((((((((((curveJob false).l 0).l 2).l 1).l 2).l 0).l 1).r 0).r 1).r 3).l 1).l 3).r 4).l 0).l 3).r 4).r 1).l 0).l 1).l 3).r 2).l 2).r 4).r 0).l 2).l 1).r 4).r 0).l 2).l 1).r 4).l 0).l 2).ok :=
  Job.join _ 1 check_llllllrrrllrllrrlllrlrrllrrllrlll check_llllllrrrllrllrrlllrlrrllrrllrllr

theorem check_llllllrrrllrllrrlllrlrrllrrllrlr : (((((((((((((((((((((((((((((((((curveJob false).l 0).l 2).l 1).l 2).l 0).l 1).r 0).r 1).r 3).l 1).l 3).r 4).l 0).l 3).r 4).r 1).l 0).l 1).l 3).r 2).l 2).r 4).r 0).l 2).l 1).r 4).r 0).l 2).l 1).r 4).l 0).r 2).ok := by
  apply Job.checked _ 8 0x210141104411080a088205080a0882210441021420280a08840504085080a08840424
  decide +kernel

theorem check_llllllrrrllrllrrlllrlrrllrrllrl : ((((((((((((((((((((((((((((((((curveJob false).l 0).l 2).l 1).l 2).l 0).l 1).r 0).r 1).r 3).l 1).l 3).r 4).l 0).l 3).r 4).r 1).l 0).l 1).l 3).r 2).l 2).r 4).r 0).l 2).l 1).r 4).r 0).l 2).l 1).r 4).l 0).ok :=
  Job.join _ 2 check_llllllrrrllrllrrlllrlrrllrrllrll check_llllllrrrllrllrrlllrlrrllrrllrlr

theorem check_llllllrrrllrllrrlllrlrrllrrllrrlll : (((((((((((((((((((((((((((((((((((curveJob false).l 0).l 2).l 1).l 2).l 0).l 1).r 0).r 1).r 3).l 1).l 3).r 4).l 0).l 3).r 4).r 1).l 0).l 1).l 3).r 2).l 2).r 4).r 0).l 2).l 1).r 4).r 0).l 2).l 1).r 4).r 0).l 1).l 0).l 4).ok := by
  apply Job.checked _ 14 0x5415080a0882208840504410284050441108220810a101411044202820428405044202120c4342023295290a521025213112909880024c1310c6098803188631020025244a48149806224c03102031826218c131006310c620400098c03180431806200c6098c1218c03100122524118c1310c60988131806218c03102031806218c0310203182630426304c60800402520311290188131806218c03102031806218c031026310c62040049806218c031026300c43180620406300c431806204c6218c4080012a4023188631026304c620406300c4318062040431826218c131026300c43180620406300c43182620406310c6200c6218c40048008c66300c431826204c609886304c4080c609886304c4098c1310c60988100062
  decide +kernel

theorem check_llllllrrrllrllrrlllrlrrllrrllrrllrl : ((((((((((((((((((((((((((((((((((((curveJob false).l 0).l 2).l 1).l 2).l 0).l 1).r 0).r 1).r 3).l 1).l 3).r 4).l 0).l 3).r 4).r 1).l 0).l 1).l 3).r 2).l 2).r 4).r 0).l 2).l 1).r 4).r 0).l 2).l 1).r 4).r 0).l 1).l 0).r 4).l 3).ok := by
  apply Job.checked _ 14 0x840504411080a08142024318c10192600486300c431826204c601886304c408006300c431826204c601886304c4080c601886304c4098c0310c60988100009304c6080c6218c4080c6218c4098c43188100086310c6010c6218c03100131806218c031026300c431806200c601884080c6018c031026300c601881018c6004c630020218c0310c6018c0004c601886300c6010203180630026300c600404098c01a520100c6218c4098c43180620406300c431806204c601886300c408004098c03180418903
  decide +kernel

theorem check_llllllrrrllrllrrlllrlrrllrrllrrllrrlllllll : (((((((((((((((((((((((((((((((((((((((((((curveJob false).l 0).l 2).l 1).l 2).l 0).l 1).r 0).r 1).r 3).l 1).l 3).r 4).l 0).l 3).r 4).r 1).l 0).l 1).l 3).r 2).l 2).r 4).r 0).l 2).l 1).r 4).r 0).l 2).l 1).r 4).r 0).l 1).l 0).r 4).r 3).l 3).l 3).l 2).l 1).l 0).l 3).l 4).ok := by
  apply Job.checked _ 8 0x6310c6204c6218c4084c601886300c4080c621806310c0090c621806310c0098c031801200c6218c4098c031006310c6204c601880098c4300c6218c400486310c6200c6218c4004c6018c0090014a402
  decide +kernel

theorem check_llllllrrrllrllrrlllrlrrllrrllrrllrrllllllrl : ((((((((((((((((((((((((((((((((((((((((((((curveJob false).l 0).l 2).l 1).l 2).l 0).l 1).r 0).r 1).r 3).l 1).l 3).r 4).l 0).l 3).r 4).r 1).l 0).l 1).l 3).r 2).l 2).r 4).r 0).l 2).l 1).r 4).r 0).l 2).l 1).r 4).r 0).l 1).l 0).r 4).r 3).l 3).l 3).l 2).l 1).l 0).l 3).r 4).l 2).ok := by
  apply Job.checked _ 1 0x2520
  decide +kernel

end StatePeaks.Proof.PlanarProof.NearRangeTree
