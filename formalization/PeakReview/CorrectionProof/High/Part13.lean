module

public import PeakReview.CorrectionProof.HighCheck

/-!
High enclosure, leaves 61286 through 65806 of 73178.
Each natural literal stores five-bit instructions in preorder, low bits first.
A branch consumes both children. Each terminal requires its exact leaf check.
-/

@[expose] public section

namespace StatePeaks.Proof.CorrectionProof.HighTree

set_option maxHeartbeats 12000000
set_option maxRecDepth 16384

theorem check_rrlllrlrlrrlrrrrlrllrlllll : ((((((((((((((((((((((((((upperJob.r 1).r 1).l 2).l 2).l 3).r 2).l 3).r 3).l 2).r 0).r 1).l 3).r 0).r 2).r 0).r 1).l 0).r 1).l 2).l 0).r 1).l 2).l 2).l 3).l 0).l 2).ok := by
  apply Job.checked _ 10 0x318063181005236302c6040c6018c104094a520104626302c604094886c605236246c304400b12362462618263044063006018c1104406302c6040c6058c1002948129480411b1824a4236246c30440624663040c300c11044c48d86089861182061806098c0104c61182608801630291b123618220312363022618261002c300c2300c60040c600c60818601822300c6018460844c304c031822300c6018213182208989198c1030c030446018c2304c0098c130446300c230426304c11018c125211b0c131822018c103181300c6088c00b0c2304c0300c608446018c2304c13182230026308c130441
  decide +kernel

theorem check_rrlllrlrlrrlrrrrlrllrllllrl : (((((((((((((((((((((((((((upperJob.r 1).r 1).l 2).l 2).l 3).r 2).l 3).r 3).l 2).r 0).r 1).l 3).r 0).r 2).r 0).r 1).l 0).r 1).l 2).l 0).r 1).l 2).l 2).l 3).l 0).r 2).l 1).ok := by
  apply Job.checked _ 10 0x9630202246c630200a4626312303123630200b180630206302c60801101290a5294802200d8c0246c6018c0802c6018c1018c13182004494a4221b181630406304c63022005294a40208d8c1246c48cc60880c60523318206246601822088016246c6040c6058c100294846c6058c1012900d8c1246c48d860880113182630404a52010d8c125211b0c130801624663040c300c1118c2304220318263181101294804363181125211b18148cc6088016246c48cc1030c13004c48cc0304c60082261826018c1118c1098c1100226302c608094806c6098c10129480430b1824a423624663044062466018c11044c48cc6080c60182231846084c609822031233182061806088c06182611806004c6118260882c308c1300c031821318223180608440
  decide +kernel

theorem check_rrlllrlrlrrlrrrrlrllrllllrr : (((((((((((((((((((((((((((upperJob.r 1).r 1).l 2).l 2).l 3).r 2).l 3).r 3).l 2).r 0).r 1).l 3).r 0).r 2).r 0).r 1).l 0).r 1).l 2).l 0).r 1).l 2).l 2).l 3).l 0).r 2).r 1).ok := by
  apply Job.checked _ 9 0x252963020101296300113180630016300c63000088014a529008236242448d8c004491b180631230058c6040c6018c080220252948402191236300148d8c48c0c48d8c080224a52110d891b18103181630400a5290046c6058c1012948043630494846c48cc608801100226300c6002c6018c60401125221b18c0818c0b1810052908d8c0b181025201b18148d891b0c11002203189181891b1810058c0b1810318163040089290a5294804110d8c0b182025290086c6092362466304400b12362462618460818c01846004400b123630206302c604014a52208d8c0a46c48d860880c48d891898609840089891b123130c13182203123300c60882c300c1308c608440630291b1236182203123318206180608826308c13040c600c031822300c60182110440
  decide +kernel

theorem check_rrlllrlrlrrlrrrrlrllrllllr : ((((((((((((((((((((((((((upperJob.r 1).r 1).l 2).l 2).l 3).r 2).l 3).r 3).l 2).r 0).r 1).l 3).r 0).r 2).r 0).r 1).l 0).r 1).l 2).l 0).r 1).l 2).l 2).l 3).l 0).r 2).ok :=
  Job.join _ 1 check_rrlllrlrlrrlrrrrlrllrllllrl check_rrlllrlrlrrlrrrrlrllrllllrr

theorem check_rrlllrlrlrrlrrrrlrllrllll : (((((((((((((((((((((((((upperJob.r 1).r 1).l 2).l 2).l 3).r 2).l 3).r 3).l 2).r 0).r 1).l 3).r 0).r 2).r 0).r 1).l 0).r 1).l 2).l 0).r 1).l 2).l 2).l 3).l 0).ok :=
  Job.join _ 2 check_rrlllrlrlrrlrrrrlrllrlllll check_rrlllrlrlrrlrrrrlrllrllllr

theorem check_rrlllrlrlrrlrrrrlrllrlllrll : (((((((((((((((((((((((((((upperJob.r 1).r 1).l 2).l 2).l 3).r 2).l 3).r 3).l 2).r 0).r 1).l 3).r 0).r 2).r 0).r 1).l 0).r 1).l 2).l 0).r 1).l 2).l 2).l 3).r 0).l 2).l 1).ok := by
  apply Job.checked _ 11 0x94a58c48c2010129631230044c604841a46048d891b1810318263040088014a4094a520088234b1810112448c0348c4c630006300c608016302c6080c6098c6044008809485294a52010402191292246008d2918d8c0b182031826246c60440089294a520104436304c63022025201b18c0898c0b181101294a42010c2c6058c0892908d8c0a5211b1233044063029198c1018c0304c110440088891b18c080291b123630206302c60801125290886c6058c1018c1318c088014a52208d8c1246c48d860880c48d860818c300260082203181630406304c6302200529480236304c63022025290086c63000630091858c02466304020898c604491b18148d89198220318148cc6080c6018260882c300c1300c6088c6084400b181630404a443631811246c6052362466088016246c61801130c13182203123300c6084c6088226302630406304c1118c230426304c11018c0a46c48cc1030c0304c011806300c1304c6008c0098c2304c110440
  decide +kernel

theorem check_rrlllrlrlrrlrrrrlrllrlllrlr : (((((((((((((((((((((((((((upperJob.r 1).r 1).l 2).l 2).l 3).r 2).l 3).r 3).l 2).r 0).r 1).l 3).r 0).r 2).r 0).r 1).l 0).r 1).l 2).l 0).r 1).l 2).l 2).l 3).r 0).l 2).r 1).ok := by
  apply Job.checked _ 9 0x94a523005296318008809624224b1800b1806318100440089294a520104434a5231318c0058c03189180220258c1052c604491818c0318c0802c48d8c0818c0b182004400a5224a529480220046c6018c0058c0318c080224a52110d8c6040448d8c080294846c6058c1012948043630494846c48d86088011018c6000c6018c080294846c6058c1012900d8c1246c48d8c0880113181630404a52010d8c125211b18131822005891b0c1030c03044c304c23002200440
  decide +kernel

theorem check_rrlllrlrlrrlrrrrlrllrlllrl : ((((((((((((((((((((((((((upperJob.r 1).r 1).l 2).l 2).l 3).r 2).l 3).r 3).l 2).r 0).r 1).l 3).r 0).r 2).r 0).r 1).l 0).r 1).l 2).l 0).r 1).l 2).l 2).l 3).r 0).l 2).ok :=
  Job.join _ 1 check_rrlllrlrlrrlrrrrlrllrlllrll check_rrlllrlrlrrlrrrrlrllrlllrlr

theorem check_rrlllrlrlrrlrrrrlrllrlllrr : ((((((((((((((((((((((((((upperJob.r 1).r 1).l 2).l 2).l 3).r 2).l 3).r 3).l 2).r 0).r 1).l 3).r 0).r 2).r 0).r 1).l 0).r 1).l 2).l 0).r 1).l 2).l 2).l 3).r 0).r 2).ok := by
  apply Job.checked _ 11 0x25291a5234a52c604020812908c404a4294a52948c02088094a4614a523125216302c224610092308129480234a58c004496302048d8c48c0c48d8c080220252900869631230058c6002c6018c104026246c6040c6058c1002c6058c1018c1318163022004404a429485294a4020880308801
  decide +kernel

theorem check_rrlllrlrlrrlrrrrlrllrlllr : (((((((((((((((((((((((((upperJob.r 1).r 1).l 2).l 2).l 3).r 2).l 3).r 3).l 2).r 0).r 1).l 3).r 0).r 2).r 0).r 1).l 0).r 1).l 2).l 0).r 1).l 2).l 2).l 3).r 0).ok :=
  Job.join _ 2 check_rrlllrlrlrrlrrrrlrllrlllrl check_rrlllrlrlrrlrrrrlrllrlllrr

theorem check_rrlllrlrlrrlrrrrlrllrlll : ((((((((((((((((((((((((upperJob.r 1).r 1).l 2).l 2).l 3).r 2).l 3).r 3).l 2).r 0).r 1).l 3).r 0).r 2).r 0).r 1).l 0).r 1).l 2).l 0).r 1).l 2).l 2).l 3).ok :=
  Job.join _ 0 check_rrlllrlrlrrlrrrrlrllrllll check_rrlllrlrlrrlrrrrlrllrlllr

theorem check_rrlllrlrlrrlrrrrlrllrllr : ((((((((((((((((((((((((upperJob.r 1).r 1).l 2).l 2).l 3).r 2).l 3).r 3).l 2).r 0).r 1).l 3).r 0).r 2).r 0).r 1).l 0).r 1).l 2).l 0).r 1).l 2).l 2).r 3).ok := by
  apply Job.checked _ 12 0x4210241100421020210240052962401211212102408062025292040222484080811904008c894900121022210241008400462230802088408482210202046410063
  decide +kernel

theorem check_rrlllrlrlrrlrrrrlrllrll : (((((((((((((((((((((((upperJob.r 1).r 1).l 2).l 2).l 3).r 2).l 3).r 3).l 2).r 0).r 1).l 3).r 0).r 2).r 0).r 1).l 0).r 1).l 2).l 0).r 1).l 2).l 2).ok :=
  Job.join _ 3 check_rrlllrlrlrrlrrrrlrllrlll check_rrlllrlrlrrlrrrrlrllrllr

theorem check_rrlllrlrlrrlrrrrlrllrlrll : (((((((((((((((((((((((((upperJob.r 1).r 1).l 2).l 2).l 3).r 2).l 3).r 3).l 2).r 0).r 1).l 3).r 0).r 2).r 0).r 1).l 0).r 1).l 2).l 0).r 1).l 2).r 2).l 0).l 1).ok := by
  apply Job.checked _ 12 0x4224840246118d2918c842242448c8922462184031a52948d23080642112448c8200c634a52c6002202463210892102218c694a46248c642108408c634b1800b180611230044948c6918c011008421024025214a44448c820808920082204622102411024100631a5294b122080204a4694858c01123089230252c630010098c03089180291b123630206302c60801100224a429481294a401104434a58c60020131806300148d8c48c0c48d8c0802202529008696300148d8c0318c0802948c626246c6000c6018c1002c6058c1018c13182004404a4294a521080430912363181005236246c6040c6058c080224a52110d8c0318103181630400a5290046c6058c1012948043630494846c300c2004406300c6040c6098c100294846c6098c1012900d8c1246c48cc6088011318248d891b12310189198c1030c03044161806098c1118c10880110062
  decide +kernel

theorem check_rrlllrlrlrrlrrrrlrllrlrlr : (((((((((((((((((((((((((upperJob.r 1).r 1).l 2).l 2).l 3).r 2).l 3).r 3).l 2).r 0).r 1).l 3).r 0).r 2).r 0).r 1).l 0).r 1).l 2).l 0).r 1).l 2).r 2).l 0).r 1).ok := by
  apply Job.checked _ 11 0x1084210294a5241082018c694a52948d231082018884601236246c630414a46300444211242040318d294a44048c032108920884000631a5204b1820b1826304100123184842106410c696302c6040048d2c6040c6058c600200246219084204634b18113182631801040918c8420c6c630016302c6040048d8c031800246c6018c081230886008840
  decide +kernel

theorem check_rrlllrlrlrrlrrrrlrllrlrl : ((((((((((((((((((((((((upperJob.r 1).r 1).l 2).l 2).l 3).r 2).l 3).r 3).l 2).r 0).r 1).l 3).r 0).r 2).r 0).r 1).l 0).r 1).l 2).l 0).r 1).l 2).r 2).l 0).ok :=
  Job.join _ 1 check_rrlllrlrlrrlrrrrlrllrlrll check_rrlllrlrlrrlrrrrlrllrlrlr

theorem check_rrlllrlrlrrlrrrrlrllrlrr : ((((((((((((((((((((((((upperJob.r 1).r 1).l 2).l 2).l 3).r 2).l 3).r 3).l 2).r 0).r 1).l 3).r 0).r 2).r 0).r 1).l 0).r 1).l 2).l 0).r 1).l 2).r 2).r 0).ok := by
  apply Job.checked _ 10 0x4210894912448c03080634a52948c0100c01
  decide +kernel

theorem check_rrlllrlrlrrlrrrrlrllrlr : (((((((((((((((((((((((upperJob.r 1).r 1).l 2).l 2).l 3).r 2).l 3).r 3).l 2).r 0).r 1).l 3).r 0).r 2).r 0).r 1).l 0).r 1).l 2).l 0).r 1).l 2).r 2).ok :=
  Job.join _ 0 check_rrlllrlrlrrlrrrrlrllrlrl check_rrlllrlrlrrlrrrrlrllrlrr

theorem check_rrlllrlrlrrlrrrrlrllrl : ((((((((((((((((((((((upperJob.r 1).r 1).l 2).l 2).l 3).r 2).l 3).r 3).l 2).r 0).r 1).l 3).r 0).r 2).r 0).r 1).l 0).r 1).l 2).l 0).r 1).l 2).ok :=
  Job.join _ 2 check_rrlllrlrlrrlrrrrlrllrll check_rrlllrlrlrrlrrrrlrllrlr

theorem check_rrlllrlrlrrlrrrrlrllrr : ((((((((((((((((((((((upperJob.r 1).r 1).l 2).l 2).l 3).r 2).l 3).r 3).l 2).r 0).r 1).l 3).r 0).r 2).r 0).r 1).l 0).r 1).l 2).l 0).r 1).r 2).ok := by
  apply Job.checked _ 7 0x10842118c0802918020
  decide +kernel

theorem check_rrlllrlrlrrlrrrrlrllr : (((((((((((((((((((((upperJob.r 1).r 1).l 2).l 2).l 3).r 2).l 3).r 3).l 2).r 0).r 1).l 3).r 0).r 2).r 0).r 1).l 0).r 1).l 2).l 0).r 1).ok :=
  Job.join _ 2 check_rrlllrlrlrrlrrrrlrllrl check_rrlllrlrlrrlrrrrlrllrr

theorem check_rrlllrlrlrrlrrrrlrlrllllllll : ((((((((((((((((((((((((((((upperJob.r 1).r 1).l 2).l 2).l 3).r 2).l 3).r 3).l 2).r 0).r 1).l 3).r 0).r 2).r 0).r 1).l 0).r 1).l 2).r 0).l 2).l 1).l 0).l 2).l 3).l 1).l 2).l 3).ok := by
  apply Job.checked _ 11 0x25294a420109290a5214a4094a521008220252420c422104419083100841906420483104841102418c404a5201252910124010441812401044184094a4224a5240804420883080841102420460125290088409060210440906218524204830108120c83110832088308c83
  decide +kernel

theorem check_rrlllrlrlrrlrrrrlrlrlllllllr : ((((((((((((((((((((((((((((upperJob.r 1).r 1).l 2).l 2).l 3).r 2).l 3).r 3).l 2).r 0).r 1).l 3).r 0).r 2).r 0).r 1).l 0).r 1).l 2).r 0).l 2).l 1).l 0).l 2).l 3).l 1).l 2).r 3).ok := by
  apply Job.checked _ 12 0x94a460490291a4644a52921062080434a52910023009291a523225211a462011294a4a1080444a5250802448c802044300d29484494a521005294952308809494402842200c414a4044a52008c49484644a489180234a423631800a46c6058c0a4611318163123089891b1800b180630011040201089485292082049044010224904411004080634a529484400a5234a46c6018c004404a58c6002013180631230058601822004494b1800892c6040c30186004404b1800b0c03040c600c0318460844163006030c030026304c1118c1304c20880311124200241100948529091292082300929490400a524009241100101124110032044018d290a5204a525088011252948c404a58c48c01131806180161806088024a4494852363123014a00880948ca92806231425100a5114011040321124110031a529189290a46c624602a4650044019189030c028446284a2015251140308c4c31800308c51142131420288042106349523115232880528023288a008820
  decide +kernel

theorem check_rrlllrlrlrrlrrrrlrlrlllllll : (((((((((((((((((((((((((((upperJob.r 1).r 1).l 2).l 2).l 3).r 2).l 3).r 3).l 2).r 0).r 1).l 3).r 0).r 2).r 0).r 1).l 0).r 1).l 2).r 0).l 2).l 1).l 0).l 2).l 3).l 1).l 2).ok :=
  Job.join _ 3 check_rrlllrlrlrrlrrrrlrlrllllllll check_rrlllrlrlrrlrrrrlrlrlllllllr

theorem check_rrlllrlrlrrlrrrrlrlrllllllr : (((((((((((((((((((((((((((upperJob.r 1).r 1).l 2).l 2).l 3).r 2).l 3).r 3).l 2).r 0).r 1).l 3).r 0).r 2).r 0).r 1).l 0).r 1).l 2).r 0).l 2).l 1).l 0).l 2).l 3).l 1).r 2).ok := by
  apply Job.checked _ 12 0x94a409189294a42048c294908348d2310089484801a52948d2922462080401a5294a40110061125214a4094a5290044008860
  decide +kernel

theorem check_rrlllrlrlrrlrrrrlrlrllllll : ((((((((((((((((((((((((((upperJob.r 1).r 1).l 2).l 2).l 3).r 2).l 3).r 3).l 2).r 0).r 1).l 3).r 0).r 2).r 0).r 1).l 0).r 1).l 2).r 0).l 2).l 1).l 0).l 2).l 3).l 1).ok :=
  Job.join _ 2 check_rrlllrlrlrrlrrrrlrlrlllllll check_rrlllrlrlrrlrrrrlrlrllllllr

theorem check_rrlllrlrlrrlrrrrlrlrlllllr : ((((((((((((((((((((((((((upperJob.r 1).r 1).l 2).l 2).l 3).r 2).l 3).r 3).l 2).r 0).r 1).l 3).r 0).r 2).r 0).r 1).l 0).r 1).l 2).r 0).l 2).l 1).l 0).l 2).l 3).r 1).ok := by
  apply Job.checked _ 13 0x25294a40148c404a4694a48148d230052948023125290a4614a5211246448d2322524024611892910c204a529008234912348c444a52008d236304c6300203189189891b18110022025294a401100644a5220a48949041188034a5294882010d294a40110c891b18c088094806c6302248d8c0b18c004400a529480411b180630226302c60186004404a52908043631800b18061801125290886c6012331821318220044008802
  decide +kernel

theorem check_rrlllrlrlrrlrrrrlrlrlllll : (((((((((((((((((((((((((upperJob.r 1).r 1).l 2).l 2).l 3).r 2).l 3).r 3).l 2).r 0).r 1).l 3).r 0).r 2).r 0).r 1).l 0).r 1).l 2).r 0).l 2).l 1).l 0).l 2).l 3).ok :=
  Job.join _ 1 check_rrlllrlrlrrlrrrrlrlrllllll check_rrlllrlrlrrlrrrrlrlrlllllr

theorem check_rrlllrlrlrrlrrrrlrlrllllr : (((((((((((((((((((((((((upperJob.r 1).r 1).l 2).l 2).l 3).r 2).l 3).r 3).l 2).r 0).r 1).l 3).r 0).r 2).r 0).r 1).l 0).r 1).l 2).r 0).l 2).l 1).l 0).l 2).r 3).ok := by
  apply Job.checked _ 8 0x4210294a5241040162429490220112400c8208089484822008118863
  decide +kernel

theorem check_rrlllrlrlrrlrrrrlrlrllll : ((((((((((((((((((((((((upperJob.r 1).r 1).l 2).l 2).l 3).r 2).l 3).r 3).l 2).r 0).r 1).l 3).r 0).r 2).r 0).r 1).l 0).r 1).l 2).r 0).l 2).l 1).l 0).l 2).ok :=
  Job.join _ 3 check_rrlllrlrlrrlrrrrlrlrlllll check_rrlllrlrlrrlrrrrlrlrllllr

theorem check_rrlllrlrlrrlrrrrlrlrlllr : ((((((((((((((((((((((((upperJob.r 1).r 1).l 2).l 2).l 3).r 2).l 3).r 3).l 2).r 0).r 1).l 3).r 0).r 2).r 0).r 1).l 0).r 1).l 2).r 0).l 2).l 1).l 0).r 2).ok := by
  apply Job.checked _ 7 0x44a48922460184034a52918403
  decide +kernel

theorem check_rrlllrlrlrrlrrrrlrlrlll : (((((((((((((((((((((((upperJob.r 1).r 1).l 2).l 2).l 3).r 2).l 3).r 3).l 2).r 0).r 1).l 3).r 0).r 2).r 0).r 1).l 0).r 1).l 2).r 0).l 2).l 1).l 0).ok :=
  Job.join _ 2 check_rrlllrlrlrrlrrrrlrlrllll check_rrlllrlrlrrlrrrrlrlrlllr

theorem check_rrlllrlrlrrlrrrrlrlrllr : (((((((((((((((((((((((upperJob.r 1).r 1).l 2).l 2).l 3).r 2).l 3).r 3).l 2).r 0).r 1).l 3).r 0).r 2).r 0).r 1).l 0).r 1).l 2).r 0).l 2).l 1).r 0).ok := by
  apply Job.checked _ 11 0x10842246348c042252448c82100634a5291a5294a4620052908c4200c22
  decide +kernel

theorem check_rrlllrlrlrrlrrrrlrlrll : ((((((((((((((((((((((upperJob.r 1).r 1).l 2).l 2).l 3).r 2).l 3).r 3).l 2).r 0).r 1).l 3).r 0).r 2).r 0).r 1).l 0).r 1).l 2).r 0).l 2).l 1).ok :=
  Job.join _ 0 check_rrlllrlrlrrlrrrrlrlrlll check_rrlllrlrlrrlrrrrlrlrllr

theorem check_rrlllrlrlrrlrrrrlrlrlr : ((((((((((((((((((((((upperJob.r 1).r 1).l 2).l 2).l 3).r 2).l 3).r 3).l 2).r 0).r 1).l 3).r 0).r 2).r 0).r 1).l 0).r 1).l 2).r 0).l 2).r 1).ok := by
  apply Job.checked _ 15 0x10846318c600200a52318084224631a4642246348c84224840048218c6948d234a429485244b12008c49184094a4011886200440
  decide +kernel

theorem check_rrlllrlrlrrlrrrrlrlrl : (((((((((((((((((((((upperJob.r 1).r 1).l 2).l 2).l 3).r 2).l 3).r 3).l 2).r 0).r 1).l 3).r 0).r 2).r 0).r 1).l 0).r 1).l 2).r 0).l 2).ok :=
  Job.join _ 1 check_rrlllrlrlrrlrrrrlrlrll check_rrlllrlrlrrlrrrrlrlrlr

theorem check_rrlllrlrlrrlrrrrlrlrr : (((((((((((((((((((((upperJob.r 1).r 1).l 2).l 2).l 3).r 2).l 3).r 3).l 2).r 0).r 1).l 3).r 0).r 2).r 0).r 1).l 0).r 1).l 2).r 0).r 2).ok := by
  apply Job.checked _ 0 0x4
  decide +kernel

theorem check_rrlllrlrlrrlrrrrlrlr : ((((((((((((((((((((upperJob.r 1).r 1).l 2).l 2).l 3).r 2).l 3).r 3).l 2).r 0).r 1).l 3).r 0).r 2).r 0).r 1).l 0).r 1).l 2).r 0).ok :=
  Job.join _ 2 check_rrlllrlrlrrlrrrrlrlrl check_rrlllrlrlrrlrrrrlrlrr

theorem check_rrlllrlrlrrlrrrrlrr : (((((((((((((((((((upperJob.r 1).r 1).l 2).l 2).l 3).r 2).l 3).r 3).l 2).r 0).r 1).l 3).r 0).r 2).r 0).r 1).l 0).r 1).r 2).ok := by
  apply Job.checked _ 0 0x4
  decide +kernel

theorem check_rrlllrlrlrrlrrrrr : (((((((((((((((((upperJob.r 1).r 1).l 2).l 2).l 3).r 2).l 3).r 3).l 2).r 0).r 1).l 3).r 0).r 2).r 0).r 1).r 0).ok := by
  apply Job.checked _ 15 0x10842110340c24210891a48949041188034a1094150340c22100231008829428180a50210520c02184444110828405200a110c434210840c404150301428405040086210c88194a101448405050940512082200621840100841
  decide +kernel

theorem check_rrlllrlrlrrr : ((((((((((((upperJob.r 1).r 1).l 2).l 2).l 3).r 2).l 3).r 3).l 2).r 0).r 1).r 3).ok := by
  apply Job.checked _ 14 0x108421060080842142009081210840806021084104841948209040184012102420804200242108100c8420c242102410c01210812108008064210040904320804210241100320820210812102019083200a109080204442102300460210800908420804210002082301084208640904400c04200842842420482010802088100c8008884190840900320480208801902420c4021024110040100409042
  decide +kernel

theorem check_rrlllrlrrlll : ((((((((((((upperJob.r 1).r 1).l 2).l 2).l 3).r 2).l 3).r 3).r 2).l 0).l 3).l 1).ok := by
  apply Job.checked _ 10 0x4210632102411024010440900320880
  decide +kernel

theorem check_rrlllrlrrllrl : (((((((((((((upperJob.r 1).r 1).l 2).l 2).l 3).r 2).l 3).r 3).r 2).l 0).l 3).r 1).l 2).ok := by
  apply Job.checked _ 10 0x10812008220480208802102411004110830900320484010642004420c24204042044409003
  decide +kernel

theorem check_rrlllrlrrllrr : (((((((((((((upperJob.r 1).r 1).l 2).l 2).l 3).r 2).l 3).r 3).r 2).l 0).l 3).r 1).r 2).ok := by
  apply Job.checked _ 12 0x420c840908118084208042082421040210411888411080090802100119082210012100408c402100420024200840046420084004840102311081210232102420062004840108201080090802088400444204840008401022190802008400884010430808401044200242008221001190802048408c042008121020210040900311080204840088401043010802048408c840106021004090811888418022210042002420084004642048408c84110242046201080204840102321024200620108021001210042002321004090802046221004190831002420c84188841888411040210041900420c41210242006420c4420c0111081210022100410c8411061210041902200c841108020864208042048219083210031108418c840104309084190230108020c84010602108200484010221808401024204642048408c4420083210620108120880210041108200c2420c840104408c4420c840104408c0420c042048408c8401080188841904021004110042048218484190440108020c22210441102020061
  decide +kernel

theorem check_rrlllrlrrllr : ((((((((((((upperJob.r 1).r 1).l 2).l 2).l 3).r 2).l 3).r 3).r 2).l 0).l 3).r 1).ok :=
  Job.join _ 2 check_rrlllrlrrllrl check_rrlllrlrrllrr

theorem check_rrlllrlrrll : (((((((((((upperJob.r 1).r 1).l 2).l 2).l 3).r 2).l 3).r 3).r 2).l 0).l 3).ok :=
  Job.join _ 1 check_rrlllrlrrlll check_rrlllrlrrllr

theorem check_rrlllrlrrlrl : ((((((((((((upperJob.r 1).r 1).l 2).l 2).l 3).r 2).l 3).r 3).r 2).l 0).r 3).l 1).ok := by
  apply Job.checked _ 2 0x108221063
  decide +kernel

theorem check_rrlllrlrrlrrl : (((((((((((((upperJob.r 1).r 1).l 2).l 2).l 3).r 2).l 3).r 3).r 2).l 0).r 3).r 1).l 2).ok := by
  apply Job.checked _ 7 0x420c840908318c8418484188812106420c82190810902420c43
  decide +kernel

theorem check_rrlllrlrrlrrrl : ((((((((((((((upperJob.r 1).r 1).l 2).l 2).l 3).r 2).l 3).r 3).r 2).l 0).r 3).r 1).r 2).l 0).ok := by
  apply Job.checked _ 6 0x1083204841908418c841046420c23
  decide +kernel

theorem check_rrlllrlrrlrrrrl : (((((((((((((((upperJob.r 1).r 1).l 2).l 2).l 3).r 2).l 3).r 3).r 2).l 0).r 3).r 1).r 2).r 0).l 3).ok := by
  apply Job.checked _ 11 0x4210012106420c44210620808420404200840088400403210810108209082210402104321004184042104021041210041108008062210042002420884004042008400484204601108021001210040808401080090810086121004200242088410464204840108008c442100410c0420c812106410c2420083210412102420081180840102401080204622102420c0410460210042004420824204812106211080208822106121024090430108408c0421023208242008400884104841108008084110800908300884010240104121064110832086408062210040900411024010802048408884180812006420c41
  decide +kernel

theorem check_rrlllrlrrlrrrrr : (((((((((((((((upperJob.r 1).r 1).l 2).l 2).l 3).r 2).l 3).r 3).r 2).l 0).r 3).r 1).r 2).r 0).r 3).ok := by
  apply Job.checked _ 11 0x108400c84090840008408c432106420c24210032102420c43004841108121002190802100400c840108220061210040908221041188602106409083110840104301082210012108018884010801908309080210631006121044200821908301082200842004321004184840108020460210240108020480188642104320084190430888420864090811108320084184841888420861210440886021064200801902420c0420c4420c41
  decide +kernel

theorem check_rrlllrlrrlrrrr : ((((((((((((((upperJob.r 1).r 1).l 2).l 2).l 3).r 2).l 3).r 3).r 2).l 0).r 3).r 1).r 2).r 0).ok :=
  Job.join _ 3 check_rrlllrlrrlrrrrl check_rrlllrlrrlrrrrr

theorem check_rrlllrlrrlrrr : (((((((((((((upperJob.r 1).r 1).l 2).l 2).l 3).r 2).l 3).r 3).r 2).l 0).r 3).r 1).r 2).ok :=
  Job.join _ 0 check_rrlllrlrrlrrrl check_rrlllrlrrlrrrr

theorem check_rrlllrlrrlrr : ((((((((((((upperJob.r 1).r 1).l 2).l 2).l 3).r 2).l 3).r 3).r 2).l 0).r 3).r 1).ok :=
  Job.join _ 2 check_rrlllrlrrlrrl check_rrlllrlrrlrrr

theorem check_rrlllrlrrlr : (((((((((((upperJob.r 1).r 1).l 2).l 2).l 3).r 2).l 3).r 3).r 2).l 0).r 3).ok :=
  Job.join _ 1 check_rrlllrlrrlrl check_rrlllrlrrlrr

theorem check_rrlllrlrrl : ((((((((((upperJob.r 1).r 1).l 2).l 2).l 3).r 2).l 3).r 3).r 2).l 0).ok :=
  Job.join _ 3 check_rrlllrlrrll check_rrlllrlrrlr

theorem check_rrlllrlrrrlll : (((((((((((((upperJob.r 1).r 1).l 2).l 2).l 3).r 2).l 3).r 3).r 2).r 0).l 3).l 0).l 1).ok := by
  apply Job.checked _ 14 0x10862a461090c1318052106308404318c1018c031801108c630406300c6104c6118c20884100886318c008405284a5080a5114a2084a501445284a2014a1288202108101083210031108321003090812006310486098c60040631800318c2100c630805280a22808409063104263184031840318063044630801318063004630806304c5008c5100222108319083210631908320c83184403182630406308c610446300c500806308c6118013184520c223142510026300c5004c5088a029061100a501083090830102420c44010832106021061204841906020064200812048419024180812106418080184c548c26308c610405288a0284840906418c45280a2210642086418c26300c6004c6098022908320c61014a2284a02106420c6418c45280a12888419063098c1288a1288a1014a0288a02844420c0420c22
  decide +kernel

theorem check_rrlllrlrrrllrl : ((((((((((((((upperJob.r 1).r 1).l 2).l 2).l 3).r 2).l 3).r 3).r 2).r 0).l 3).l 0).r 1).l 0).ok := by
  apply Job.checked _ 10 0x1086098c600406318013180630820088c6098c1018c609842098c601842318063084100086018c1318c208026300c6088c6018c010406304c6080c6118c0088c6018403184630026300c1118a20044131806300c2098c23040630006300c23182130046300c231801300c601822098c1308c501441118c1300c5008c51142128822
  decide +kernel

theorem check_rrlllrlrrrllrrl : (((((((((((((((upperJob.r 1).r 1).l 2).l 2).l 3).r 2).l 3).r 3).r 2).r 0).l 3).l 0).r 1).r 0).l 1).ok := by
  apply Job.checked _ 12 0x1084218063182008024218013180631820080c6300063180630042098c6108c6018c11040100884304c63002031806304c6080263184131846308220044430086098c1004c6018c2018c031842098c0308c6104c60980208806304c6100c6098c1104c6118c2080c609846018c030822010c6080c631820098c0318c210401318c1018c031841118c031801318063002208086018c610026308c610406300c6008c6100c60184630801118c03180131822018c031802318402a466118c2004c6118c2098c1008c60182628040088c6018c0118c2018c0308c0098a0308c510440098c6100c6018c1104c60184630820318263004630806300c230022318263004630806300c230026300c231841104c60182630046304c2080c601846304263044628806300c1288a0088c611806300c2098a130046288a128826280a228405280a1104c6118a00944508042
  decide +kernel

theorem check_rrlllrlrrrllrrrll : (((((((((((((((((upperJob.r 1).r 1).l 2).l 2).l 3).r 2).l 3).r 3).r 2).r 0).l 3).l 0).r 1).r 0).r 1).l 2).l 2).ok := by
  apply Job.checked _ 12 0x4210c131806300203180630026304c6098c1108011108608086098c1004c6098c230406300c131802098c0304c6008c60844200884218010108608086098c61040131826304c608806304c031822080c6098c231841018c0304c608846300c2318413180608826304c23184100841210c1018c1318c008006318203182630401318c2098c23184110026304c60984031826018c0104c6098c1100c601846018c2088c601846018c2098c110440210c60802631820318c03180210406300c630021318c0098c601842080c6018c030846318003184208026300c6104c6118c2080c6118063082231806118c2098c030441018c6080c6018c2088c6098c1018c03044131826118c2080c601826118c2098c1008c601826118c030826308c1018c231801104c601826118c030820104c630826304c2018c2300c608446308c6004c608826300c231841018c1308c031841118c1308c031806104c608820
  decide +kernel

theorem check_rrlllrlrrrllrrrlr : (((((((((((((((((upperJob.r 1).r 1).l 2).l 2).l 3).r 2).l 3).r 3).r 2).r 0).l 3).l 0).r 1).r 0).r 1).l 2).r 2).ok := by
  apply Job.checked _ 8 0x4210863040631801318063082008801218c1018c1318c00802431826300c200886018c0308c600841010c0318c1004c630806300c2080c630406304c0118c1300c608826300c23184100820
  decide +kernel

theorem check_rrlllrlrrrllrrrl : ((((((((((((((((upperJob.r 1).r 1).l 2).l 2).l 3).r 2).l 3).r 3).r 2).r 0).l 3).l 0).r 1).r 0).r 1).l 2).ok :=
  Job.join _ 2 check_rrlllrlrrrllrrrll check_rrlllrlrrrllrrrlr

theorem check_rrlllrlrrrllrrrr : ((((((((((((((((upperJob.r 1).r 1).l 2).l 2).l 3).r 2).l 3).r 3).r 2).r 0).l 3).l 0).r 1).r 0).r 1).r 2).ok := by
  apply Job.checked _ 4 0x42108608020
  decide +kernel

theorem check_rrlllrlrrrllrrr : (((((((((((((((upperJob.r 1).r 1).l 2).l 2).l 3).r 2).l 3).r 3).r 2).r 0).l 3).l 0).r 1).r 0).r 1).ok :=
  Job.join _ 2 check_rrlllrlrrrllrrrl check_rrlllrlrrrllrrrr

theorem check_rrlllrlrrrllrr : ((((((((((((((upperJob.r 1).r 1).l 2).l 2).l 3).r 2).l 3).r 3).r 2).r 0).l 3).l 0).r 1).r 0).ok :=
  Job.join _ 1 check_rrlllrlrrrllrrl check_rrlllrlrrrllrrr

theorem check_rrlllrlrrrllr : (((((((((((((upperJob.r 1).r 1).l 2).l 2).l 3).r 2).l 3).r 3).r 2).r 0).l 3).l 0).r 1).ok :=
  Job.join _ 0 check_rrlllrlrrrllrl check_rrlllrlrrrllrr

theorem check_rrlllrlrrrll : ((((((((((((upperJob.r 1).r 1).l 2).l 2).l 3).r 2).l 3).r 3).r 2).r 0).l 3).l 0).ok :=
  Job.join _ 1 check_rrlllrlrrrlll check_rrlllrlrrrllr

theorem check_rrlllrlrrrlrll : ((((((((((((((upperJob.r 1).r 1).l 2).l 2).l 3).r 2).l 3).r 3).r 2).r 0).l 3).r 0).l 1).l 0).ok := by
  apply Job.checked _ 14 0x4210a9180a50a0a80808318405284a5104a528445280a2080a509445284a228805280a22882022005404a5094811000420c800908321063111012108201080080840106121062190840008118c4540ca5084a528405280a5108202106419083188841908009064200832106120c03088842150408c2101084304202940420483194a508084190630840548ca842420184a50a0a5080840906120c6021405280a211481210602108310c831848548c052808419063094a12942021044208242086418c25280a1294022942121004090801908320c4420c2418c402944528825280a22880420c8418c2420c832106320c61294051140528025114a1090832106320c6210085094841840528484184a50108309083080042008400c84190831802420883210631108120484010240808401064190800908008061
  decide +kernel

theorem check_rrlllrlrrrlrlr : ((((((((((((((upperJob.r 1).r 1).l 2).l 2).l 3).r 2).l 3).r 3).r 2).r 0).l 3).r 0).l 1).r 0).ok := by
  apply Job.checked _ 10 0x4210a540c28204600908540c20294284210008065294202100419063080a5014a021063010a02940411083188242008400c841848410c61008a5010830108020c2420083210032106420c0101080210032100420060090802048401080080840108000461
  decide +kernel

theorem check_rrlllrlrrrlrl : (((((((((((((upperJob.r 1).r 1).l 2).l 2).l 3).r 2).l 3).r 3).r 2).r 0).l 3).r 0).l 1).ok :=
  Job.join _ 0 check_rrlllrlrrrlrll check_rrlllrlrrrlrlr

end StatePeaks.Proof.CorrectionProof.HighTree
