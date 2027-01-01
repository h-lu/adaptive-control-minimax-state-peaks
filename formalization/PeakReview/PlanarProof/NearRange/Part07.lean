module

public import PeakReview.PlanarProof.CurveCheck

/-!
NearRange enclosure, leaves 32534 through 37238 of 45992.
Each natural literal stores five-bit instructions in preorder, low bits first.
A branch consumes both children. Each terminal requires its exact leaf check.
-/

@[expose] public section

namespace StatePeaks.Proof.PlanarProof.NearRangeTree
open StatePeaks.Proof.CorrectionProof

set_option maxHeartbeats 12000000
set_option maxRecDepth 16384

theorem check_llllllrrrllrllrrlllrlrrlrrrlrrrrlllr : (((((((((((((((((((((((((((((((((((((curveJob false).l 0).l 2).l 1).l 2).l 0).l 1).r 0).r 1).r 3).l 1).l 3).r 4).l 0).l 3).r 4).r 1).l 0).l 1).l 3).r 2).l 2).r 4).r 0).l 2).r 1).r 4).r 0).l 2).r 1).r 0).r 4).r 3).l 3).l 1).l 0).r 4).ok := by
  apply Job.checked _ 16 0x15080a52908108219040a524124401210820529225240090949129204c63042910122100284012948008488c91052200908400294a42031829120c1488891004122101318863102631009480484a4023244848801488c63102910026304c04a402318c1098c102446311220048202529200432a0c1489080a52110108400294a400111080a5214a4204a406305220812948026498014880448840318c122100489060a4410192231881424464012208088420214a4894a42009900488c6400291052248802425201212231880098c0310c60188101001420294a400121223180122129208c60188131806218c031020020c1488c6098c1000c6018c0090c6098c1018c131820018c031801200244a482421000a1223200910509121220912231806304291192231801200c609889118c131804318840a12232441320082252010409118c4300c6218c400522318063002400448404c6018c0098c031801218c1488c601006300c6004c6018c0090c6018c0098c0200222252410061
  decide +kernel

theorem check_llllllrrrllrllrrlllrlrrlrrrlrrrrllr : ((((((((((((((((((((((((((((((((((((curveJob false).l 0).l 2).l 1).l 2).l 0).l 1).r 0).r 1).r 3).l 1).l 3).r 4).l 0).l 3).r 4).r 1).l 0).l 1).l 3).r 2).l 2).r 4).r 0).l 2).r 1).r 4).r 0).l 2).r 1).r 0).r 4).r 3).l 3).l 1).r 0).ok := by
  apply Job.checked _ 11 0x18c6080c630401318c1018c608024318263048630122318883052200406304c63040442089121082052920820218c131824318863102631824318c12040031826300c60048630522318c1205060a446305223182408004081294840231826304c609006304c60a44021904488c601889480414202949046401044a48208006304c6098c1200c6098c431881010c6018c021900488c601006310c6200c6018883052200026488c442446200c601886300c4004800a52900444
  decide +kernel

theorem check_llllllrrrllrllrrlllrlrrlrrrlrrrrlr : (((((((((((((((((((((((((((((((((((curveJob false).l 0).l 2).l 1).l 2).l 0).l 1).r 0).r 1).r 3).l 1).l 3).r 4).l 0).l 3).r 4).r 1).l 0).l 1).l 3).r 2).l 2).r 4).r 0).l 2).r 1).r 4).r 0).l 2).r 1).r 0).r 4).r 3).l 3).r 1).ok := by
  apply Job.checked _ 13 0x6304c63040431922018c60802442088411000a5244a52000446304c609108410294844041829121014a422010204a402319040a524121014a409490220192231881318c00a440421000a5290804840529480022002948044420294a481324c00a4404a42630522010c9120c148828489091040012520115084002949129204c9118c448829100484052922524098c44208910522008884182948046304c04a40209900488c6220094804120809480430a128024c00a4464a001488884a40242520104024a4024202948529080c630429100c602449490c62002442029490463052242520100201252010480
  decide +kernel

theorem check_llllllrrrllrllrrlllrlrrlrrrlrrrrr : ((((((((((((((((((((((((((((((((((curveJob false).l 0).l 2).l 1).l 2).l 0).l 1).r 0).r 1).r 3).l 1).l 3).r 4).l 0).l 3).r 4).r 1).l 0).l 1).l 3).r 2).l 2).r 4).r 0).l 2).r 1).r 4).r 0).l 2).r 1).r 0).r 4).r 3).r 3).ok := by
  apply Job.checked _ 0 0x5
  decide +kernel

theorem check_llllllrrrllrllrrlllrlrrlrrrr : (((((((((((((((((((((((((((((curveJob false).l 0).l 2).l 1).l 2).l 0).l 1).r 0).r 1).r 3).l 1).l 3).r 4).l 0).l 3).r 4).r 1).l 0).l 1).l 3).r 2).l 2).r 4).r 0).l 2).r 1).r 4).r 0).r 2).ok := by
  apply Job.checked _ 9 0x21080850840428404084040800508221010200842000401082102840108400804202042028210284040142088405040a1014110820424
  decide +kernel

theorem check_llllllrrrllrllrrlllrlrrr : (((((((((((((((((((((((((curveJob false).l 0).l 2).l 1).l 2).l 0).l 1).r 0).r 1).r 3).l 1).l 3).r 4).l 0).l 3).r 4).r 1).l 0).l 1).l 3).r 2).l 2).r 4).r 0).r 2).ok := by
  apply Job.checked _ 3 0x8411080a081
  decide +kernel

theorem check_llllllrrrllrllrrlllrr : ((((((((((((((((((((((curveJob false).l 0).l 2).l 1).l 2).l 0).l 1).r 0).r 1).r 3).l 1).l 3).r 4).l 0).l 3).r 4).r 1).l 0).l 1).l 3).r 2).r 2).ok := by
  apply Job.checked _ 0 0x8
  decide +kernel

theorem check_llllllrrrllrllrrllr : ((((((((((((((((((((curveJob false).l 0).l 2).l 1).l 2).l 0).l 1).r 0).r 1).r 3).l 1).l 3).r 4).l 0).l 3).r 4).r 1).l 0).l 1).r 3).ok := by
  apply Job.checked _ 0 0x5
  decide +kernel

theorem check_llllllrrrllrllrrlrll : (((((((((((((((((((((curveJob false).l 0).l 2).l 1).l 2).l 0).l 1).r 0).r 1).r 3).l 1).l 3).r 4).l 0).l 3).r 4).r 1).l 0).r 1).l 3).l 0).ok := by
  apply Job.checked _ 16 0x2101420884042142029490463040948048410c820529088c6218c40812900826304c0488c609809118c030081224484a402420294a40010509118084a4020912920806305223188910509119220812242521118c122440298c4301223244630009104c921806310c00912242446304084a402318040a44018509121220a446300c4018c1310c60188009129209060a44630522318040a129008c60988102446304c6004c6080800a4423180601886300c031026300c1310c609880098c0304c43182620404
  decide +kernel

theorem check_llllllrrrllrllrrlrlrl : ((((((((((((((((((((((curveJob false).l 0).l 2).l 1).l 2).l 0).l 1).r 0).r 1).r 3).l 1).l 3).r 4).l 0).l 3).r 4).r 1).l 0).r 1).l 3).r 0).l 4).ok := by
  apply Job.checked _ 14 0x54202842521121224252010426304c6098c408408404c8020c1084084040242026310c031886004c5018c0080c621806310c00990031401004c609900018c1400241210141068405080840142101098c04010440028411014202142024090424a5200a5214a420025204a401225244a409201290248631001498063002402520125204912922520490004a520025204a42002520310814a406224c031026304c608406300c60048009442
  decide +kernel

theorem check_llllllrrrllrllrrlrlrrl : (((((((((((((((((((((((curveJob false).l 0).l 2).l 1).l 2).l 0).l 1).r 0).r 1).r 3).l 1).l 3).r 4).l 0).l 3).r 4).r 1).l 0).r 1).l 3).r 0).r 4).l 2).ok := by
  apply Job.checked _ 13 0x25244a4814a520025204a4040812922524025244a409200244a4294848948529080c60a4440252900129480244a4294840948529080800a520125204a4214a409484204a429484294852902481000804a4024a5200a5204a421025204a4814a5200a5214a420004094a4014a409484204a4094842948529480210008948529081290a52408129225240a5204912922524004004a4294a481025214a420225214a4204a5200a5214a4200012948029485290800402520105290a52900409480c44a406204094852908129025240812909889304c4000240252010522
  decide +kernel

theorem check_llllllrrrllrllrrlrlrrrlll : ((((((((((((((((((((((((((curveJob false).l 0).l 2).l 1).l 2).l 0).l 1).r 0).r 1).r 3).l 1).l 3).r 4).l 0).l 3).r 4).r 1).l 0).r 1).l 3).r 0).r 4).r 2).l 2).l 2).l 4).ok := by
  apply Job.checked _ 14 0x8404c6218084a402098c03188600486410c8018810212242440420294a40010509480484a402090c609886304c03200408028411084102100908404283052231829120c1488014252012122425201042032446301220a1290090948041011084052900848318291212200826320013188631001200a6300c6005223244630024424464882848909104803182630406304c608006300c600486488c03188600509118c009001198c131804198c0310c60188131806218c031020221294802948486304c4008c6018c0098c1218c1310013188631006310c0090011210142028204c6098c40a0c800408405042210100401
  decide +kernel

theorem check_llllllrrrllrllrrlrlrrrllrll : ((((((((((((((((((((((((((((curveJob false).l 0).l 2).l 1).l 2).l 0).l 1).r 0).r 1).r 3).l 1).l 3).r 4).l 0).l 3).r 4).r 1).l 0).r 1).l 3).r 0).r 4).r 2).l 2).l 2).r 4).l 1).l 0).ok := by
  apply Job.checked _ 11 0x20c60980830486300c43188620506098800a10820408404c6018884a402098c820408488c802441424484882431886300c40802841108084023180631026310c03180620428404c6400210210101022
  decide +kernel

theorem check_llllllrrrllrllrrlrlrrrllrlrlll : (((((((((((((((((((((((((((((((curveJob false).l 0).l 2).l 1).l 2).l 0).l 1).r 0).r 1).r 3).l 1).l 3).r 4).l 0).l 3).r 4).r 1).l 0).r 1).l 3).r 0).r 4).r 2).l 2).l 2).r 4).l 1).r 0).l 1).l 2).l 0).ok := by
  apply Job.checked _ 9 0x21014a40949009490c910002421010a5204a48032086310291004131809118c8005220a122424484880101922420291050912129008202212922524018c448802425244a4813182622440104014202948529081290a521011060a44640122200484052902524018c130122009084042949129200c60a4463008010424
  decide +kernel

theorem check_llllllrrrllrllrrlrlrrrllrlrllr : (((((((((((((((((((((((((((((((curveJob false).l 0).l 2).l 1).l 2).l 0).l 1).r 0).r 1).r 3).l 1).l 3).r 4).l 0).l 3).r 4).r 1).l 0).r 1).l 3).r 0).r 4).r 2).l 2).l 2).r 4).l 1).r 0).l 1).l 2).r 0).ok := by
  apply Job.checked _ 14 0x150802529200484012949002098c431880420094a48010489490484244640122088c6304204a520088c62180631881320800a5201100640122319000a4414252900048405294900208108025290248011904489094a480100244a52100906320814a482425241004831889301280102949046300c442520104020a5214a420118c431806204c60812900908410c820529208c6218c4080494804120023318c1018c6200283052232446300263180120406300c802440318c0098c03180400486300632a1290090948441488c601886310c620029100c8018c43002948046320014a4022010802524121044a4820a4484a4894900248909490484a489490020244102109118c0424410892231809118c1488203188602446300c6010c91188009001198c431806204c601886300c408064
  decide +kernel

theorem check_llllllrrrllrllrrlrlrrrllrlrll : ((((((((((((((((((((((((((((((curveJob false).l 0).l 2).l 1).l 2).l 0).l 1).r 0).r 1).r 3).l 1).l 3).r 4).l 0).l 3).r 4).r 1).l 0).r 1).l 3).r 0).r 4).r 2).l 2).l 2).r 4).l 1).r 0).l 1).l 2).ok :=
  Job.join _ 0 check_llllllrrrllrllrrlrlrrrllrlrlll check_llllllrrrllrllrrlrlrrrllrlrllr

theorem check_llllllrrrllrllrrlrlrrrllrlrlr : ((((((((((((((((((((((((((((((curveJob false).l 0).l 2).l 1).l 2).l 0).l 1).r 0).r 1).r 3).l 1).l 3).r 4).l 0).l 3).r 4).r 1).l 0).r 1).l 3).r 0).r 4).r 2).l 2).l 2).r 4).l 1).r 0).l 1).r 2).ok := by
  apply Job.checked _ 3 0x84110822081
  decide +kernel

theorem check_llllllrrrllrllrrlrlrrrllrlrl : (((((((((((((((((((((((((((((curveJob false).l 0).l 2).l 1).l 2).l 0).l 1).r 0).r 1).r 3).l 1).l 3).r 4).l 0).l 3).r 4).r 1).l 0).r 1).l 3).r 0).r 4).r 2).l 2).l 2).r 4).l 1).r 0).l 1).ok :=
  Job.join _ 2 check_llllllrrrllrllrrlrlrrrllrlrll check_llllllrrrllrllrrlrlrrrllrlrlr

theorem check_llllllrrrllrllrrlrlrrrllrlrr : (((((((((((((((((((((((((((((curveJob false).l 0).l 2).l 1).l 2).l 0).l 1).r 0).r 1).r 3).l 1).l 3).r 4).l 0).l 3).r 4).r 1).l 0).r 1).l 3).r 0).r 4).r 2).l 2).l 2).r 4).l 1).r 0).r 1).ok := by
  apply Job.checked _ 12 0x2101298c0318063008142086410204a48948124008c60212900826300c6218012252411900310c621806400814a4094808200466488c602441424464890910020198c141820489080a5241010949049118c1318204880648909100c8225201040142520119224244008c884a429484864112920802420294a4004a52009108219040a52410041425214a42442089100484a42948086411292080209002
  decide +kernel

theorem check_llllllrrrllrllrrlrlrrrllrlr : ((((((((((((((((((((((((((((curveJob false).l 0).l 2).l 1).l 2).l 0).l 1).r 0).r 1).r 3).l 1).l 3).r 4).l 0).l 3).r 4).r 1).l 0).r 1).l 3).r 0).r 4).r 2).l 2).l 2).r 4).l 1).r 0).ok :=
  Job.join _ 1 check_llllllrrrllrllrrlrlrrrllrlrl check_llllllrrrllrllrrlrlrrrllrlrr

theorem check_llllllrrrllrllrrlrlrrrllrl : (((((((((((((((((((((((((((curveJob false).l 0).l 2).l 1).l 2).l 0).l 1).r 0).r 1).r 3).l 1).l 3).r 4).l 0).l 3).r 4).r 1).l 0).r 1).l 3).r 0).r 4).r 2).l 2).l 2).r 4).l 1).ok :=
  Job.join _ 0 check_llllllrrrllrllrrlrlrrrllrll check_llllllrrrllrllrrlrlrrrllrlr

theorem check_llllllrrrllrllrrlrlrrrllrr : (((((((((((((((((((((((((((curveJob false).l 0).l 2).l 1).l 2).l 0).l 1).r 0).r 1).r 3).l 1).l 3).r 4).l 0).l 3).r 4).r 1).l 0).r 1).l 3).r 0).r 4).r 2).l 2).l 2).r 4).r 1).ok := by
  apply Job.checked _ 10 0x8420814200948048411004a4020a129009080252010486310c031826004c8018c430024018c0488c60a0c1024414244848808489091042032009118c0488284a40242448488010110949046310084a4294848648802098c1300c6218c4098c40048008908221040a101410c6018884040800420
  decide +kernel

theorem check_llllllrrrllrllrrlrlrrrllr : ((((((((((((((((((((((((((curveJob false).l 0).l 2).l 1).l 2).l 0).l 1).r 0).r 1).r 3).l 1).l 3).r 4).l 0).l 3).r 4).r 1).l 0).r 1).l 3).r 0).r 4).r 2).l 2).l 2).r 4).ok :=
  Job.join _ 1 check_llllllrrrllrllrrlrlrrrllrl check_llllllrrrllrllrrlrlrrrllrr

theorem check_llllllrrrllrllrrlrlrrrll : (((((((((((((((((((((((((curveJob false).l 0).l 2).l 1).l 2).l 0).l 1).r 0).r 1).r 3).l 1).l 3).r 4).l 0).l 3).r 4).r 1).l 0).r 1).l 3).r 0).r 4).r 2).l 2).l 2).ok :=
  Job.join _ 4 check_llllllrrrllrllrrlrlrrrlll check_llllllrrrllrllrrlrlrrrllr

theorem check_llllllrrrllrllrrlrlrrrlr : (((((((((((((((((((((((((curveJob false).l 0).l 2).l 1).l 2).l 0).l 1).r 0).r 1).r 3).l 1).l 3).r 4).l 0).l 3).r 4).r 1).l 0).r 1).l 3).r 0).r 4).r 2).l 2).r 2).ok := by
  apply Job.checked _ 1 0x2101
  decide +kernel

theorem check_llllllrrrllrllrrlrlrrrl : ((((((((((((((((((((((((curveJob false).l 0).l 2).l 1).l 2).l 0).l 1).r 0).r 1).r 3).l 1).l 3).r 4).l 0).l 3).r 4).r 1).l 0).r 1).l 3).r 0).r 4).r 2).l 2).ok :=
  Job.join _ 2 check_llllllrrrllrllrrlrlrrrll check_llllllrrrllrllrrlrlrrrlr

theorem check_llllllrrrllrllrrlrlrrrr : ((((((((((((((((((((((((curveJob false).l 0).l 2).l 1).l 2).l 0).l 1).r 0).r 1).r 3).l 1).l 3).r 4).l 0).l 3).r 4).r 1).l 0).r 1).l 3).r 0).r 4).r 2).r 2).ok := by
  apply Job.checked _ 0 0x5
  decide +kernel

theorem check_llllllrrrllrllrrlrlrrr : (((((((((((((((((((((((curveJob false).l 0).l 2).l 1).l 2).l 0).l 1).r 0).r 1).r 3).l 1).l 3).r 4).l 0).l 3).r 4).r 1).l 0).r 1).l 3).r 0).r 4).r 2).ok :=
  Job.join _ 2 check_llllllrrrllrllrrlrlrrrl check_llllllrrrllrllrrlrlrrrr

theorem check_llllllrrrllrllrrlrlrr : ((((((((((((((((((((((curveJob false).l 0).l 2).l 1).l 2).l 0).l 1).r 0).r 1).r 3).l 1).l 3).r 4).l 0).l 3).r 4).r 1).l 0).r 1).l 3).r 0).r 4).ok :=
  Job.join _ 2 check_llllllrrrllrllrrlrlrrl check_llllllrrrllrllrrlrlrrr

theorem check_llllllrrrllrllrrlrlr : (((((((((((((((((((((curveJob false).l 0).l 2).l 1).l 2).l 0).l 1).r 0).r 1).r 3).l 1).l 3).r 4).l 0).l 3).r 4).r 1).l 0).r 1).l 3).r 0).ok :=
  Job.join _ 4 check_llllllrrrllrllrrlrlrl check_llllllrrrllrllrrlrlrr

theorem check_llllllrrrllrllrrlrl : ((((((((((((((((((((curveJob false).l 0).l 2).l 1).l 2).l 0).l 1).r 0).r 1).r 3).l 1).l 3).r 4).l 0).l 3).r 4).r 1).l 0).r 1).l 3).ok :=
  Job.join _ 0 check_llllllrrrllrllrrlrll check_llllllrrrllrllrrlrlr

theorem check_llllllrrrllrllrrlrr : ((((((((((((((((((((curveJob false).l 0).l 2).l 1).l 2).l 0).l 1).r 0).r 1).r 3).l 1).l 3).r 4).l 0).l 3).r 4).r 1).l 0).r 1).r 3).ok := by
  apply Job.checked _ 0 0x5
  decide +kernel

theorem check_llllllrrrllrllrrlr : (((((((((((((((((((curveJob false).l 0).l 2).l 1).l 2).l 0).l 1).r 0).r 1).r 3).l 1).l 3).r 4).l 0).l 3).r 4).r 1).l 0).r 1).ok :=
  Job.join _ 3 check_llllllrrrllrllrrlrl check_llllllrrrllrllrrlrr

theorem check_llllllrrrllrllrrrlll : (((((((((((((((((((((curveJob false).l 0).l 2).l 1).l 2).l 0).l 1).r 0).r 1).r 3).l 1).l 3).r 4).l 0).l 3).r 4).r 1).r 0).l 1).l 0).l 4).ok := by
  apply Job.checked _ 15 0x18c4318813188631804098c4318813188631021000c6098c1098c431881018c0310c601881010a6300c431806204c609886304c4000c609886304c4018c1310c609880000c601886300c4098c1310c609880018c1310c60988031826218c131000004c609886300c4018c0310c601880090603188631804098c6010c6300813188631026310c60188108006304c6200c6098803188631006300c43180620001214a8420880a101098c43188031886310013188631006310c6200203188631006310c620026310c6200c62190400401118c13182131826304203180630426304c608000219003200142004188494a4014a5200a5204a52008400118c0310c60188031826218c03100120c01
  decide +kernel

theorem check_llllllrrrllrllrrrllrllll : (((((((((((((((((((((((((curveJob false).l 0).l 2).l 1).l 2).l 0).l 1).r 0).r 1).r 3).l 1).l 3).r 4).l 0).l 3).r 4).r 1).r 0).l 1).l 0).r 4).l 0).l 1).l 3).l 4).ok := by
  apply Job.checked _ 15 0x52a06631820318c0218c431881000c6218c4098c1318c1010c6098c101004420284042840486310c6204c601886300c4080c601886300c4098c0310c601881000c6218c4098c0310c601881018c0310c60188131806218c031020004c63040630083118c431880318863102131806218c031020200c6098c1218c0318213188631020018c4318813188631026300c431806204002210142024298c1318863102031806300243188631006310c620026300c60048031826310c620406300c600486310c6200c6218c4004c6018c009001198c0310c6098c1200623188631026300c43180620026310c6080c6218c408404004424a429484094a4014a4294a40108002
  decide +kernel

theorem check_llllllrrrllrllrrrllrlllrl : ((((((((((((((((((((((((((curveJob false).l 0).l 2).l 1).l 2).l 0).l 1).r 0).r 1).r 3).l 1).l 3).r 4).l 0).l 3).r 4).r 1).r 0).l 1).l 0).r 4).l 0).l 1).l 3).r 4).l 0).ok := by
  apply Job.checked _ 16 0x1508218c13182131886310204202842020218c13188631020318c0218c1318203188631020010c6098c431881018c6010c6018c1098c4318810008110108221040a108001080910802081018c4318813188631026310c630081080a6304c6090c6218c4098c4318813188631021000c630086310c60800631804318863100009066300c4194c6098c1218c4318813188631026310c620420018c6010c6218c4000c6018c0218c031804004833180620c20110c6098c1098c6010c630081021014202431826310c630401018c0318203182630426310c63008100086304c6098c131881000c6098c1018c131821318c0218c60102001022021080110840408404803188631804098c1318c0210c6300863180408405318263048631820318c1010c6304063182020406300c6010c6098c0200c6018c0218c6004c60900120cc6218c020ca6310c6204c63040631820218c6080c6098c1010203180630086300c6004c609006300c6010c6018c0098c020024198c6080c601061008811092948429485290a52100402
  decide +kernel

theorem check_llllllrrrllrllrrrllrlllrr : ((((((((((((((((((((((((((curveJob false).l 0).l 2).l 1).l 2).l 0).l 1).r 0).r 1).r 3).l 1).l 3).r 4).l 0).l 3).r 4).r 1).r 0).l 1).l 0).r 4).l 0).l 1).l 3).r 4).r 0).ok := by
  apply Job.checked _ 6 0x18c43188131886310213180631086300c621026300c6210c6018c4204204a48949022
  decide +kernel

theorem check_llllllrrrllrllrrrllrlllr : (((((((((((((((((((((((((curveJob false).l 0).l 2).l 1).l 2).l 0).l 1).r 0).r 1).r 3).l 1).l 3).r 4).l 0).l 3).r 4).r 1).r 0).l 1).l 0).r 4).l 0).l 1).l 3).r 4).ok :=
  Job.join _ 0 check_llllllrrrllrllrrrllrlllrl check_llllllrrrllrllrrrllrlllrr

theorem check_llllllrrrllrllrrrllrlll : ((((((((((((((((((((((((curveJob false).l 0).l 2).l 1).l 2).l 0).l 1).r 0).r 1).r 3).l 1).l 3).r 4).l 0).l 3).r 4).r 1).r 0).l 1).l 0).r 4).l 0).l 1).l 3).ok :=
  Job.join _ 4 check_llllllrrrllrllrrrllrllll check_llllllrrrllrllrrrllrlllr

theorem check_llllllrrrllrllrrrllrllr : ((((((((((((((((((((((((curveJob false).l 0).l 2).l 1).l 2).l 0).l 1).r 0).r 1).r 3).l 1).l 3).r 4).l 0).l 3).r 4).r 1).r 0).l 1).l 0).r 4).l 0).l 1).r 3).ok := by
  apply Job.checked _ 0 0x5
  decide +kernel

theorem check_llllllrrrllrllrrrllrll : (((((((((((((((((((((((curveJob false).l 0).l 2).l 1).l 2).l 0).l 1).r 0).r 1).r 3).l 1).l 3).r 4).l 0).l 3).r 4).r 1).r 0).l 1).l 0).r 4).l 0).l 1).ok :=
  Job.join _ 3 check_llllllrrrllrllrrrllrlll check_llllllrrrllrllrrrllrllr

theorem check_llllllrrrllrllrrrllrlrll : (((((((((((((((((((((((((curveJob false).l 0).l 2).l 1).l 2).l 0).l 1).r 0).r 1).r 3).l 1).l 3).r 4).l 0).l 3).r 4).r 1).r 0).l 1).l 0).r 4).l 0).r 1).l 3).l 4).ok := by
  apply Job.checked _ 14 0x52a066304c63008631804080c6098c102122318813188631001011094a480118c43180620026300c431806204c601886300c408006310c6204c601886300c4080c601886300c4098c0310c60188100026300c601066310c6204c6218c4080c601886300c4080803182631804318c020406304c6080c6218c4098c431881000884202040108091082200820529219240a4c0310c601881018c0310c60188131806218c031020018c43188131806218c03102031806218c031026300c43180620400088c6098c100cc6218c4098c131821018c0310c60188101001109290a5214a52008002
  decide +kernel

theorem check_llllllrrrllrllrrrllrlrlr : (((((((((((((((((((((((((curveJob false).l 0).l 2).l 1).l 2).l 0).l 1).r 0).r 1).r 3).l 1).l 3).r 4).l 0).l 3).r 4).r 1).r 0).l 1).l 0).r 4).l 0).r 1).l 3).r 4).ok := by
  apply Job.checked _ 18 0x542100098c631020318c60100131826304c609006304c6098c120024318c0218c431881014c6098c131824018c13182630480098c1318c0218c6010203182631804318c02040120cc6098c120c0631820318c1004c63040631820090a842081318263048630122318863052200409301091052232089118c14882022524108653182630486304c63040431826304c608004018c6010c6300813188631026310c62040020c2031826304c609003218c1318203188631020298c0318863102031806310c6204013182631804318c02040631820318c1218c43188100024198c131824180c63040631820098c6080c630401214c6098c1218c4318813188631026310c620420018c6010c6300813188631026310c620400218c4318813188631026310c6204c6218c408400318c0218c601026310c6204c6218c40800408c06304c6304063048019020109290a5214a52008002
  decide +kernel

theorem check_llllllrrrllrllrrrllrlrl : ((((((((((((((((((((((((curveJob false).l 0).l 2).l 1).l 2).l 0).l 1).r 0).r 1).r 3).l 1).l 3).r 4).l 0).l 3).r 4).r 1).r 0).l 1).l 0).r 4).l 0).r 1).l 3).ok :=
  Job.join _ 4 check_llllllrrrllrllrrrllrlrll check_llllllrrrllrllrrrllrlrlr

theorem check_llllllrrrllrllrrrllrlrr : ((((((((((((((((((((((((curveJob false).l 0).l 2).l 1).l 2).l 0).l 1).r 0).r 1).r 3).l 1).l 3).r 4).l 0).l 3).r 4).r 1).r 0).l 1).l 0).r 4).l 0).r 1).r 3).ok := by
  apply Job.checked _ 0 0x5
  decide +kernel

theorem check_llllllrrrllrllrrrllrlr : (((((((((((((((((((((((curveJob false).l 0).l 2).l 1).l 2).l 0).l 1).r 0).r 1).r 3).l 1).l 3).r 4).l 0).l 3).r 4).r 1).r 0).l 1).l 0).r 4).l 0).r 1).ok :=
  Job.join _ 3 check_llllllrrrllrllrrrllrlrl check_llllllrrrllrllrrrllrlrr

theorem check_llllllrrrllrllrrrllrl : ((((((((((((((((((((((curveJob false).l 0).l 2).l 1).l 2).l 0).l 1).r 0).r 1).r 3).l 1).l 3).r 4).l 0).l 3).r 4).r 1).r 0).l 1).l 0).r 4).l 0).ok :=
  Job.join _ 1 check_llllllrrrllrllrrrllrll check_llllllrrrllrllrrrllrlr

theorem check_llllllrrrllrllrrrllrr : ((((((((((((((((((((((curveJob false).l 0).l 2).l 1).l 2).l 0).l 1).r 0).r 1).r 3).l 1).l 3).r 4).l 0).l 3).r 4).r 1).r 0).l 1).l 0).r 4).r 0).ok := by
  apply Job.checked _ 7 0x6304c6098c431881000c6098c1018c131881318c0218c601020010c631026318043188631020018c031881318863102631804318863102100081
  decide +kernel

theorem check_llllllrrrllrllrrrllr : (((((((((((((((((((((curveJob false).l 0).l 2).l 1).l 2).l 0).l 1).r 0).r 1).r 3).l 1).l 3).r 4).l 0).l 3).r 4).r 1).r 0).l 1).l 0).r 4).ok :=
  Job.join _ 0 check_llllllrrrllrllrrrllrl check_llllllrrrllrllrrrllrr

theorem check_llllllrrrllrllrrrll : ((((((((((((((((((((curveJob false).l 0).l 2).l 1).l 2).l 0).l 1).r 0).r 1).r 3).l 1).l 3).r 4).l 0).l 3).r 4).r 1).r 0).l 1).l 0).ok :=
  Job.join _ 4 check_llllllrrrllrllrrrlll check_llllllrrrllrllrrrllr

theorem check_llllllrrrllrllrrrlr : ((((((((((((((((((((curveJob false).l 0).l 2).l 1).l 2).l 0).l 1).r 0).r 1).r 3).l 1).l 3).r 4).l 0).l 3).r 4).r 1).r 0).l 1).r 0).ok := by
  apply Job.checked _ 7 0x252131824498093002631820318c1004803182649801218c6080c6304013182631824018c0318263040009004
  decide +kernel

theorem check_llllllrrrllrllrrrl : (((((((((((((((((((curveJob false).l 0).l 2).l 1).l 2).l 0).l 1).r 0).r 1).r 3).l 1).l 3).r 4).l 0).l 3).r 4).r 1).r 0).l 1).ok :=
  Job.join _ 0 check_llllllrrrllrllrrrll check_llllllrrrllrllrrrlr

theorem check_llllllrrrllrllrrrrll : (((((((((((((((((((((curveJob false).l 0).l 2).l 1).l 2).l 0).l 1).r 0).r 1).r 3).l 1).l 3).r 4).l 0).l 3).r 4).r 1).r 0).r 1).l 0).l 4).ok := by
  apply Job.checked _ 14 0x542086304c60910822524119004a482081080252011922425241002410929208a842529080484244840122088084a4024252049040418c1489091192208040088494a420118c0310c60188131806218c031020200a6310c6204c6218c4098c4318813188631021000c630086310c620406300c4318062040412529000452a1094a40012129490020a1290a521020c148802318063002402129008c6018c0004c6018c0090c6098c1018c131820018c03180120022125214a420118c0310c60188031826218c03100120c01
  decide +kernel

theorem check_llllllrrrllrllrrrrlrll : (((((((((((((((((((((((curveJob false).l 0).l 2).l 1).l 2).l 0).l 1).r 0).r 1).r 3).l 1).l 3).r 4).l 0).l 3).r 4).r 1).r 0).r 1).l 0).r 4).l 0).l 1).ok := by
  apply Job.checked _ 18 0x14a8400c63040631820098c1318263048031826304c609001218c6010c630081420263010802441488c60a448488c9104091044042529000c6098c102440121294840242122424484880148840090c63008631804098c1318263048031826304c609001424c14202910122118c1318c0218c601020090c630483018c6080c630401318c1018c608024418c600522424464882048848410c602449300c448826300c8020814a48202442080c6098c13182400c8100849485294902011508018c14244848820420294a42011106488c630020488484a521018c131820488020a1004a40630122018c13180048822200c60a129008c6300810212231801425201212900820221004a4894852402108005294800248802420094852902524080c630029121223244102440104c6018834252908046310c620426310c6204c6218c400404004424a4294a48100883
  decide +kernel

theorem check_llllllrrrllrllrrrrlrlr : (((((((((((((((((((((((curveJob false).l 0).l 2).l 1).l 2).l 0).l 1).r 0).r 1).r 3).l 1).l 3).r 4).l 0).l 3).r 4).r 1).r 0).r 1).l 0).r 4).l 0).r 1).ok := by
  apply Job.checked _ 14 0x542085318c1018c60802840529088c60a12908801221044a4863112209904489094904910402421000a5244a4814a489490203188631009300c44980620429490401040342524121292082831809400c40a52908042015094a400121224252410028411290a521018c600522018c1489060a44020803090424a4894912920402
  decide +kernel

theorem check_llllllrrrllrllrrrrlrl : ((((((((((((((((((((((curveJob false).l 0).l 2).l 1).l 2).l 0).l 1).r 0).r 1).r 3).l 1).l 3).r 4).l 0).l 3).r 4).r 1).r 0).r 1).l 0).r 4).l 0).ok :=
  Job.join _ 1 check_llllllrrrllrllrrrrlrll check_llllllrrrllrllrrrrlrlr

theorem check_llllllrrrllrllrrrrlrr : ((((((((((((((((((((((curveJob false).l 0).l 2).l 1).l 2).l 0).l 1).r 0).r 1).r 3).l 1).l 3).r 4).l 0).l 3).r 4).r 1).r 0).r 1).l 0).r 4).r 0).ok := by
  apply Job.checked _ 7 0x18c1318863102031826310c630401004c630086300c6080c6098c608084018c1318203180630406304c63040420024
  decide +kernel

theorem check_llllllrrrllrllrrrrlr : (((((((((((((((((((((curveJob false).l 0).l 2).l 1).l 2).l 0).l 1).r 0).r 1).r 3).l 1).l 3).r 4).l 0).l 3).r 4).r 1).r 0).r 1).l 0).r 4).ok :=
  Job.join _ 0 check_llllllrrrllrllrrrrlrl check_llllllrrrllrllrrrrlrr

theorem check_llllllrrrllrllrrrrl : ((((((((((((((((((((curveJob false).l 0).l 2).l 1).l 2).l 0).l 1).r 0).r 1).r 3).l 1).l 3).r 4).l 0).l 3).r 4).r 1).r 0).r 1).l 0).ok :=
  Job.join _ 4 check_llllllrrrllrllrrrrll check_llllllrrrllrllrrrrlr

theorem check_llllllrrrllrllrrrrr : ((((((((((((((((((((curveJob false).l 0).l 2).l 1).l 2).l 0).l 1).r 0).r 1).r 3).l 1).l 3).r 4).l 0).l 3).r 4).r 1).r 0).r 1).r 0).ok := by
  apply Job.checked _ 7 0x6318243180630026304c630081200c6098c1218c4318813182631086304c63040408004
  decide +kernel

theorem check_llllllrrrllrllrrrr : (((((((((((((((((((curveJob false).l 0).l 2).l 1).l 2).l 0).l 1).r 0).r 1).r 3).l 1).l 3).r 4).l 0).l 3).r 4).r 1).r 0).r 1).ok :=
  Job.join _ 0 check_llllllrrrllrllrrrrl check_llllllrrrllrllrrrrr

theorem check_llllllrrrllrllrrr : ((((((((((((((((((curveJob false).l 0).l 2).l 1).l 2).l 0).l 1).r 0).r 1).r 3).l 1).l 3).r 4).l 0).l 3).r 4).r 1).r 0).ok :=
  Job.join _ 1 check_llllllrrrllrllrrrl check_llllllrrrllrllrrrr

theorem check_llllllrrrllrlr : (((((((((((((((curveJob false).l 0).l 2).l 1).l 2).l 0).l 1).r 0).r 1).r 3).l 1).l 3).r 4).l 0).r 3).ok := by
  apply Job.checked _ 0 0x5
  decide +kernel

theorem check_llllllrrrllrr : ((((((((((((((curveJob false).l 0).l 2).l 1).l 2).l 0).l 1).r 0).r 1).r 3).l 1).l 3).r 4).r 0).ok := by
  apply Job.checked _ 10 0x1525080a9004c6218a5090a500408410c6220601912909921225290812948401318c1018c62002401524484a9024264980431821200264200140508021000a024318c40190142028404800a10801026304c6098c1200c6098c13182400508410012012922529010294a4204a5210252908081018c44a521019290808031886300c60100108880
  decide +kernel

theorem check_llllllrrrlr : ((((((((((((curveJob false).l 0).l 2).l 1).l 2).l 0).l 1).r 0).r 1).r 3).l 1).r 3).ok := by
  apply Job.checked _ 0 0x5
  decide +kernel

theorem check_llllllrrrrll : (((((((((((((curveJob false).l 0).l 2).l 1).l 2).l 0).l 1).r 0).r 1).r 3).r 1).l 3).l 4).ok := by
  apply Job.checked _ 10 0x84110821129008a50148522104420844202830504080694a420100a84202041069481290004442104025290804841108204c630026304c608020294c32a06140c644a4294a481008054200820d28480294812908002205080a1080042842001021010252900529480094812408129018a201889484c031020115060a446300c4098c131801018c131820018c1294203010320c25284c5220634010808480
  decide +kernel

theorem check_llllllrrrrlrlllll : ((((((((((((((((((curveJob false).l 0).l 2).l 1).l 2).l 0).l 1).r 0).r 1).r 3).r 1).l 3).r 4).l 0).l 1).l 3).l 0).l 4).ok := by
  apply Job.checked _ 8 0x21014a4094a4010a529005290248101900488c60a441288024252049801118c1011094804630086304c402122318013180031804098c0310c609801018c1310c600081
  decide +kernel

theorem check_llllllrrrrlrllllrl : (((((((((((((((((((curveJob false).l 0).l 2).l 1).l 2).l 0).l 1).r 0).r 1).r 3).r 1).l 3).r 4).l 0).l 1).l 3).l 0).r 4).l 1).ok := by
  apply Job.checked _ 16 0x14c8218c031026300c4318863008109900411082190408408405080840948529490204a409480244a48949029491290252020409490c04a48949001488804a4022884329508404c6018c0098c600488410c820406310c042520104c9118c1010c62190031020088424a5200a5214a420008c6018c4098c0310c6218c100428404c640021025214a429484001110822008405040a5290052902521081060a4464a0014882910129025210a4c0320891052201122288401850840429481244a48949000121014112902521025244a4800082531826318010a0c8004094852908048405294802948529080020212902520009080a5204a40010483090a84208132006311000a520120c80052900886310c031109481241040948046304c03188631026310014a520008c8018c8004294804448909480484a402098c0318c008489290400a4424202848909104a231829100c802446488c40a446300c608522004a211060
  decide +kernel

theorem check_llllllrrrrlrllllrr : (((((((((((((((((((curveJob false).l 0).l 2).l 1).l 2).l 0).l 1).r 0).r 1).r 3).r 1).l 3).r 4).l 0).l 1).l 3).l 0).r 4).r 1).ok := by
  apply Job.checked _ 12 0x8411044208802081400c802086300c4420800a1010200842021205290a52102529004894912920529218c148820025214a4204a409480244a48948124098c44892922524004000a5290804948529085290a52049020319040a446410c820529208291008542029480464012900886304c60100948048320014a402420294804431806218c0310204a4020a129008c8200a50090822524118c4014a010483024a520042
  decide +kernel

theorem check_llllllrrrrlrllllr : ((((((((((((((((((curveJob false).l 0).l 2).l 1).l 2).l 0).l 1).r 0).r 1).r 3).r 1).l 3).r 4).l 0).l 1).l 3).l 0).r 4).ok :=
  Job.join _ 1 check_llllllrrrrlrllllrl check_llllllrrrrlrllllrr

theorem check_llllllrrrrlrllll : (((((((((((((((((curveJob false).l 0).l 2).l 1).l 2).l 0).l 1).r 0).r 1).r 3).r 1).l 3).r 4).l 0).l 1).l 3).l 0).ok :=
  Job.join _ 4 check_llllllrrrrlrlllll check_llllllrrrrlrllllr

theorem check_llllllrrrrlrlllrl : ((((((((((((((((((curveJob false).l 0).l 2).l 1).l 2).l 0).l 1).r 0).r 1).r 3).r 1).l 3).r 4).l 0).l 1).l 3).r 0).l 4).ok := by
  apply Job.checked _ 11 0x831886310084a4084880208929088c621904025292004632081418204a5240082031806310c00a521121004a4023244848801011084a4894850910002318c0220c91190048822004494a401118c131820488c60a44840522000c601886300c40a446304c4488c9118c408001018c131800488c601886300c4004c601886300c408081
  decide +kernel

end StatePeaks.Proof.PlanarProof.NearRangeTree
