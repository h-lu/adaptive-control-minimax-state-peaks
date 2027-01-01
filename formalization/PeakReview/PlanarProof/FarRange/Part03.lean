module

public import PeakReview.PlanarProof.CurveCheck

/-!
FarRange enclosure, leaves 14198 through 18828 of 58247.
Each natural literal stores five-bit instructions in preorder, low bits first.
A branch consumes both children. Each terminal requires its exact leaf check.
-/

@[expose] public section

namespace StatePeaks.Proof.PlanarProof.FarRangeTree
open StatePeaks.Proof.CorrectionProof

set_option maxHeartbeats 12000000
set_option maxRecDepth 16384

theorem check_llllllrrlrrlrlr : ((((((((((((((((curveJob true).l 0).l 2).l 1).l 2).l 0).l 1).r 0).r 1).l 3).r 3).r 4).l 2).r 1).l 0).r 4).ok := by
  apply Job.checked _ 18 0x25214a4894812408129480294a4804a4894a480084014a4294912920406400c8018814a422025214a48948124080c6019002212900926018040a520100294a42041829101290a5244a48101900320062052900801224a5004494a4814a409480894a4004a404081080a0894812902480118c8004c601129209094804631801200294a42010129225240a5244a4814a489490294912902481080063010948041318c00912902482419000a529080464012900880298c01a0654a40600cc30a520124c0311080a52010529008854202340d06400244a409225244a481008014a42948402005290a52049129024810212231800420294a4001052900809491292052948029480894a4204a4240810609889490463180131804019004a0062050609129209080a52012129008800a52900440090a50a52100828401224980801520105294840830522025214a4894902032006300c40a440084a908909121014882512122401224a521020c14880128824181084040840483
  decide +kernel

theorem check_llllllrrlrrlrr : (((((((((((((((curveJob true).l 0).l 2).l 1).l 2).l 0).l 1).r 0).r 1).l 3).r 3).r 4).l 2).r 1).r 0).ok := by
  apply Job.checked _ 6 0x21290152040c2818108420891010821004
  decide +kernel

theorem check_llllllrrlrrrlllll : ((((((((((((((((((curveJob true).l 0).l 2).l 1).l 2).l 0).l 1).r 0).r 1).l 3).r 3).r 4).r 2).l 0).l 1).l 3).l 4).l 2).ok := by
  apply Job.checked _ 10 0x210808108021080042810108021004002442108004284200102048401080048042028405084048042001021004210008108420200048842001420204090841020421000210808088401080050801001409080a0084050009001
  decide +kernel

theorem check_llllllrrlrrrllllr : ((((((((((((((((((curveJob true).l 0).l 2).l 1).l 2).l 0).l 1).r 0).r 1).l 3).r 3).r 4).r 2).l 0).l 1).l 3).l 4).r 2).ok := by
  apply Job.checked _ 12 0x1500284a142028411082040842020094a0081080a048420204202009d01284e73802539420080e73802739c0139c20081050a0a14142002100414a008405290a5214a410864420880210040828420014080840500414254040840405288a418d08400284040208868420202a0a100508021000a100080a5020a8200a139c254102029401014a500108020252802042028404084042840508081080840041428400a10210142021014a429482294852904219043080a502101285080a100404a520c6028408401080a0014202840028405050a10100408405080a10100405288a51086329408420252806328408401080a101014a22944218ca502100404010040842020421000a0402a00840508221040800129405281082202508001421000a10808508080a5114a210c68420014010840408404014202828428420014200808408405080a10100405288a51086308044
  decide +kernel

theorem check_llllllrrlrrrllll : (((((((((((((((((curveJob true).l 0).l 2).l 1).l 2).l 0).l 1).r 0).r 1).l 3).r 3).r 4).r 2).l 0).l 1).l 3).l 4).ok :=
  Job.join _ 2 check_llllllrrlrrrlllll check_llllllrrlrrrllllr

theorem check_llllllrrlrrrlllr : (((((((((((((((((curveJob true).l 0).l 2).l 1).l 2).l 0).l 1).r 0).r 1).l 3).r 3).r 4).r 2).l 0).l 1).l 3).r 4).ok := by
  apply Job.checked _ 11 0x14a501508090a101420420283a044420812210820108204e811d02021003a04409007390e73808141c0811d024082841100420081048201508091080a108201080048042008410273a0424208101ce0420080204242008400074090800401200252950508085081050a1044040840108205084008840020214a02a1044048008020421010210802020420081210822020090084050800102420080204442008420800a10800408121004200142020408810210142028421010008042028420444208102100401080210400502021004090822108000014200840900081022210442088420040010841088420844208102100405080a0444080008022
  decide +kernel

theorem check_llllllrrlrrrlll : ((((((((((((((((curveJob true).l 0).l 2).l 1).l 2).l 0).l 1).r 0).r 1).l 3).r 3).r 4).r 2).l 0).l 1).l 3).ok :=
  Job.join _ 4 check_llllllrrlrrrllll check_llllllrrlrrrlllr

theorem check_llllllrrlrrrllrlll : (((((((((((((((((((curveJob true).l 0).l 2).l 1).l 2).l 0).l 1).r 0).r 1).l 3).r 3).r 4).r 2).l 0).l 1).r 3).l 1).l 4).l 0).ok := by
  apply Job.checked _ 16 0x2100420084050042004094a02942501408404c6400280208218d0802083294c802083294264010418465284a51040840504184484050429408420821a0684050429408410681882222101189080a101410a5014a14210441043194a1284a50802841104294a00880841062421042942540408410681884440c41421014202528048404a5280020a068405014108818848420a81a062120080a1042090408108020084202820900410484110440024
  decide +kernel

theorem check_llllllrrlrrrllrllr : (((((((((((((((((((curveJob true).l 0).l 2).l 1).l 2).l 0).l 1).r 0).r 1).l 3).r 3).r 4).r 2).l 0).l 1).r 3).l 1).l 4).r 0).ok := by
  apply Job.checked _ 16 0x8411080a1042210801020421080910800408420284048841020210a5018c6200c631824004a5094a1098c6010c601886300c408068300c4198c4318c4010c6218c620081294263182031824318c009066318011802031826304c6090082942528426301041a062018c13182630480294a1094a1294210a0c64002620868408600910802083115060202832020214a0294250942641806218c0080c6098c101065415030210020c28420204202418808410c6218c4098c4080a509425094a009900405041a0602210418828320c2020c2218c041006310c601880418c0301041002818908405041110840086301014100640500410081a10420480
  decide +kernel

theorem check_llllllrrlrrrllrll : ((((((((((((((((((curveJob true).l 0).l 2).l 1).l 2).l 0).l 1).r 0).r 1).l 3).r 3).r 4).r 2).l 0).l 1).r 3).l 1).l 4).ok :=
  Job.join _ 0 check_llllllrrlrrrllrlll check_llllllrrlrrrllrllr

theorem check_llllllrrlrrrllrlrlll : (((((((((((((((((((((curveJob true).l 0).l 2).l 1).l 2).l 0).l 1).r 0).r 1).l 3).r 3).r 4).r 2).l 0).l 1).r 3).l 1).r 4).l 0).l 4).l 1).ok := by
  apply Job.checked _ 18 0x8284a5280a802080014a429425180a6310c631004194a12840948125094002802332026304c60a0c23048032426304c609001020c0304c6218c031006300c408083294652808528068400a5098c131065284a1014064010041065284a1420830a062420c6009004050809044180a519485284a11a0c63100841020420284010401065280a329485189054208340c43004452a080420802946531826304c4020c23108329425080a52980620c6500465280a329462018c6080c80a08042080420080a084194a12942508ca50a08528c4042088220830888840100410624210429405194a428c45401042946201501410a518905280400950340d00405082106242104411042946529400094a129420020621110820c40
  decide +kernel

theorem check_llllllrrlrrrllrlrllrl : ((((((((((((((((((((((curveJob true).l 0).l 2).l 1).l 2).l 0).l 1).r 0).r 1).l 3).r 3).r 4).r 2).l 0).l 1).r 3).l 1).r 4).l 0).l 4).r 1).l 0).ok := by
  apply Job.checked _ 14 0x8420284202129425194a01a10142104084a5014081a068005080a084188a5194a328c45400a518805281032a06140d08081080a08418448404a8014a32942012104194a32940518505120a20810820c222210141062
  decide +kernel

theorem check_llllllrrlrrrllrlrllrrl : (((((((((((((((((((((((curveJob true).l 0).l 2).l 1).l 2).l 0).l 1).r 0).r 1).l 3).r 3).r 4).r 2).l 0).l 1).r 3).l 1).r 4).l 0).l 4).r 1).r 0).l 2).ok := by
  apply Job.checked _ 16 0x2101420002a0a1021080040129425284c630406310c63040120c65284a32940509405280a0094a028423014a028ca5190a50140528023018c131824318c4020c6310020a0c6008c6018812010840028488c63002031806300c4080c6018c0098c600486310a8180a50a0610050808c483180231806204c6020864010408080194a4298c4318c120065284c6218c62008308ca5194a3094a5084a5094a10846029425194a3214a1180c6098c1318263048031826304c6090010210142021318063050610026300c600485280a142023020653180620ca6300c4184c601883294284046040c22018c6080c6020c2218c4318062002042026300c8000c80110630100121012044020c224200802105281000a10100825280a32a0a901882194c6218c131003094a6300c418ca50142100ca5214a0280a50046031808318020990042081018c80050020ca5014c6218c431003294a108065280a5098c0318062010630444194a12942100c25284a508c06300c6000c6018c0005080a101080c8019000a0041844442101121004102840483
  decide +kernel

theorem check_llllllrrlrrrllrlrllrrr : (((((((((((((((((((((((curveJob true).l 0).l 2).l 1).l 2).l 0).l 1).r 0).r 1).l 3).r 3).r 4).r 2).l 0).l 1).r 3).l 1).r 4).l 0).l 4).r 1).r 0).r 2).ok := by
  apply Job.checked _ 1 0x1500
  decide +kernel

theorem check_llllllrrlrrrllrlrllrr : ((((((((((((((((((((((curveJob true).l 0).l 2).l 1).l 2).l 0).l 1).r 0).r 1).l 3).r 3).r 4).r 2).l 0).l 1).r 3).l 1).r 4).l 0).l 4).r 1).r 0).ok :=
  Job.join _ 2 check_llllllrrlrrrllrlrllrrl check_llllllrrlrrrllrlrllrrr

theorem check_llllllrrlrrrllrlrllr : (((((((((((((((((((((curveJob true).l 0).l 2).l 1).l 2).l 0).l 1).r 0).r 1).l 3).r 3).r 4).r 2).l 0).l 1).r 3).l 1).r 4).l 0).l 4).r 1).ok :=
  Job.join _ 0 check_llllllrrlrrrllrlrllrl check_llllllrrlrrrllrlrllrr

theorem check_llllllrrlrrrllrlrll : ((((((((((((((((((((curveJob true).l 0).l 2).l 1).l 2).l 0).l 1).r 0).r 1).l 3).r 3).r 4).r 2).l 0).l 1).r 3).l 1).r 4).l 0).l 4).ok :=
  Job.join _ 1 check_llllllrrlrrrllrlrlll check_llllllrrlrrrllrlrllr

theorem check_llllllrrlrrrllrlrlrlll : (((((((((((((((((((((((curveJob true).l 0).l 2).l 1).l 2).l 0).l 1).r 0).r 1).l 3).r 3).r 4).r 2).l 0).l 1).r 3).l 1).r 4).l 0).r 4).l 1).l 2).l 0).ok := by
  apply Job.checked _ 23 0x14a3294a52146519465290a3208a519484114a32906528ca4194a1280a1284a042104318c1018c13182129868198c431881080082940840465420230a062018c6080c6018c1098c031821000a50206540c2818086405063040429428418080a0821a104180a5414831a0600a1041a0a840465094081a06200908318c00200841082418c0318004010821041418c142080401080904142080111052a00822083284a04208820d0808c484110400448421014110820501121044048220c65280a32948519465284622a065420880a08820c43014a329485194a1194a3188a8194a8410681a08540c2310ca50206528ca8410631002229465194a3294851946229425014250940840504410632942528405290a3120a81886029465194a328408410a50080829408410621844442104405080104841083
  decide +kernel

theorem check_llllllrrlrrrllrlrlrllrl : ((((((((((((((((((((((((curveJob true).l 0).l 2).l 1).l 2).l 0).l 1).r 0).r 1).l 3).r 3).r 4).r 2).l 0).l 1).r 3).l 1).r 4).l 0).r 4).l 1).l 2).r 0).l 3).ok := by
  apply Job.checked _ 6 0x8420884110442081001082210141004
  decide +kernel

theorem check_llllllrrlrrrllrlrlrllrrl : (((((((((((((((((((((((((curveJob true).l 0).l 2).l 1).l 2).l 0).l 1).r 0).r 1).l 3).r 3).r 4).r 2).l 0).l 1).r 3).l 1).r 4).l 0).r 4).l 1).l 2).r 0).r 3).l 4).ok := by
  apply Job.checked _ 17 0x14a528000494254a40908c05094a5010a50942508ca5214610210821106220c4318c0210083112631004094a84108008065280a4294632946329465190a519483294a82000540d0102069300c1318863042429426310c63040419506018c420c2831060298c131880318812986530c2530c20414c8020831150820c203182630406300c4095032a06101066405004106029425098c131826300c1200a8420880a0821806840108090611210040108010a5098c43188631020194a1284050210431826300c1019004050809002318263040841004194a1284c6218c04100540c030a104405041888329485194652846542008410854208820ca100ca509420420880208318402
  decide +kernel

theorem check_llllllrrlrrrllrlrlrllrrr : (((((((((((((((((((((((((curveJob true).l 0).l 2).l 1).l 2).l 0).l 1).r 0).r 1).l 3).r 3).r 4).r 2).l 0).l 1).r 3).l 1).r 4).l 0).r 4).l 1).l 2).r 0).r 3).r 4).ok := by
  apply Job.checked _ 17 0x14a5014a0418832940101420294a329425194a5180a32946518400294a3014a0284a50946029463010a5214a428c0342085094a1284a14190120d030190601106204a5098c6200653188309508400830a1041808541886300c62108528506218c1318c021083014a5094a1098c6090c5300863048418ca5094a1094a12942108008310c6304842a0c43180631084180a52850530086310c601083194a1284a1000232950540088410a53106508083194a1284014210422108220c609106404863180441881200424208842100200810210802086405063040431826218c13100630504410204190040408410811088300ca52940428c052946028c85280a3194a54208340c80294250a10841080420082106018440
  decide +kernel

theorem check_llllllrrlrrrllrlrlrllrr : ((((((((((((((((((((((((curveJob true).l 0).l 2).l 1).l 2).l 0).l 1).r 0).r 1).l 3).r 3).r 4).r 2).l 0).l 1).r 3).l 1).r 4).l 0).r 4).l 1).l 2).r 0).r 3).ok :=
  Job.join _ 4 check_llllllrrlrrrllrlrlrllrrl check_llllllrrlrrrllrlrlrllrrr

theorem check_llllllrrlrrrllrlrlrllr : (((((((((((((((((((((((curveJob true).l 0).l 2).l 1).l 2).l 0).l 1).r 0).r 1).l 3).r 3).r 4).r 2).l 0).l 1).r 3).l 1).r 4).l 0).r 4).l 1).l 2).r 0).ok :=
  Job.join _ 3 check_llllllrrlrrrllrlrlrllrl check_llllllrrlrrrllrlrlrllrr

theorem check_llllllrrlrrrllrlrlrll : ((((((((((((((((((((((curveJob true).l 0).l 2).l 1).l 2).l 0).l 1).r 0).r 1).l 3).r 3).r 4).r 2).l 0).l 1).r 3).l 1).r 4).l 0).r 4).l 1).l 2).ok :=
  Job.join _ 0 check_llllllrrlrrrllrlrlrlll check_llllllrrlrrrllrlrlrllr

theorem check_llllllrrlrrrllrlrlrlr : ((((((((((((((((((((((curveJob true).l 0).l 2).l 1).l 2).l 0).l 1).r 0).r 1).l 3).r 3).r 4).r 2).l 0).l 1).r 3).l 1).r 4).l 0).r 4).l 1).r 2).ok := by
  apply Job.checked _ 1 0x1500
  decide +kernel

theorem check_llllllrrlrrrllrlrlrl : (((((((((((((((((((((curveJob true).l 0).l 2).l 1).l 2).l 0).l 1).r 0).r 1).l 3).r 3).r 4).r 2).l 0).l 1).r 3).l 1).r 4).l 0).r 4).l 1).ok :=
  Job.join _ 2 check_llllllrrlrrrllrlrlrll check_llllllrrlrrrllrlrlrlr

theorem check_llllllrrlrrrllrlrlrrlll : ((((((((((((((((((((((((curveJob true).l 0).l 2).l 1).l 2).l 0).l 1).r 0).r 1).l 3).r 3).r 4).r 2).l 0).l 1).r 3).l 1).r 4).l 0).r 4).r 1).l 2).l 0).l 3).ok := by
  apply Job.checked _ 7 0x210142101401041210242021420240a10141082
  decide +kernel

theorem check_llllllrrlrrrllrlrlrrllrl : (((((((((((((((((((((((((curveJob true).l 0).l 2).l 1).l 2).l 0).l 1).r 0).r 1).l 3).r 3).r 4).r 2).l 0).l 1).r 3).l 1).r 4).l 0).r 4).r 1).l 2).l 0).r 3).l 4).ok := by
  apply Job.checked _ 16 0x8420212940529421290a51948129483114a32806840505280a1281080a0c1311082010008d0820c45280a0298c0310650190041068020a509405021044106208d08020830a10808408420812a1011a00129405020a0405041850808d0808082194a128ca329425190a520d0840425294050a1080a088208632950820c6042083294a1421014110410c652840841061114a1281084050442028204434202320ca51946528ca30a0a5014284106218022
  decide +kernel

theorem check_llllllrrlrrrllrlrlrrllrrlll : ((((((((((((((((((((((((((((curveJob true).l 0).l 2).l 1).l 2).l 0).l 1).r 0).r 1).l 3).r 3).r 4).r 2).l 0).l 1).r 3).l 1).r 4).l 0).r 4).r 1).l 2).l 0).r 3).r 4).l 2).l 1).l 0).ok := by
  apply Job.checked _ 8 0x14a1290a42942520ca50946329463294050a1084202141048420224110408863
  decide +kernel

theorem check_llllllrrlrrrllrlrlrrllrrllrll : ((((((((((((((((((((((((((((((curveJob true).l 0).l 2).l 1).l 2).l 0).l 1).r 0).r 1).l 3).r 3).r 4).r 2).l 0).l 1).r 3).l 1).r 4).l 0).r 4).r 1).l 2).l 0).r 3).r 4).l 2).l 1).r 0).l 3).l 3).ok := by
  apply Job.checked _ 16 0x210142028018c6200c6218c03102031886300c4098c431881000c630086300c43180620406300c4318062050631046300c40800131828018c0410284040832008410280090809020121003182631801098c13180620406304c6081064050410408411082040222101400c6098c121906104c6304014184630024020c6098c0018c6004c600022418c03180111008198c1318c1020c63040208106300c42a06029405021011850310108098c1318063002032008219004102011103094a1280a50850841108204434202340c0242006300c43188631021318064102641106410410810840508084484048042028404201102242101410c8021010a00840488404884050440104420282208108844
  decide +kernel

theorem check_llllllrrlrrrllrlrlrrllrrllrlr : ((((((((((((((((((((((((((((((curveJob true).l 0).l 2).l 1).l 2).l 0).l 1).r 0).r 1).l 3).r 3).r 4).r 2).l 0).l 1).r 3).l 1).r 4).l 0).r 4).r 1).l 2).l 0).r 3).r 4).l 2).l 1).r 0).l 3).r 3).ok := by
  apply Job.checked _ 16 0x20a529425014083188630086310a62906031884008c601884194a0418c431884118a420ca5318863008231484194a12840008c65284a029401280a509401008a8294c53008531882214c520883194a1280a500405294a1294c4118a4218a420c632942008865280a50040129425014a0080a509425284052840528405280a12802528405284a0294012802528401
  decide +kernel

theorem check_llllllrrlrrrllrlrlrrllrrllrl : (((((((((((((((((((((((((((((curveJob true).l 0).l 2).l 1).l 2).l 0).l 1).r 0).r 1).l 3).r 3).r 4).r 2).l 0).l 1).r 3).l 1).r 4).l 0).r 4).r 1).l 2).l 0).r 3).r 4).l 2).l 1).r 0).l 3).ok :=
  Job.join _ 3 check_llllllrrlrrrllrlrlrrllrrllrll check_llllllrrlrrrllrlrlrrllrrllrlr

theorem check_llllllrrlrrrllrlrlrrllrrllrr : (((((((((((((((((((((((((((((curveJob true).l 0).l 2).l 1).l 2).l 0).l 1).r 0).r 1).l 3).r 3).r 4).r 2).l 0).l 1).r 3).l 1).r 4).l 0).r 4).r 1).l 2).l 0).r 3).r 4).l 2).l 1).r 0).r 3).ok := by
  apply Job.checked _ 9 0x528ca5094a1094a129421014a0290a509481014a501485284a408865284a429423188a51948528465284a328c2529422190a50946528c83
  decide +kernel

theorem check_llllllrrlrrrllrlrlrrllrrllr : ((((((((((((((((((((((((((((curveJob true).l 0).l 2).l 1).l 2).l 0).l 1).r 0).r 1).l 3).r 3).r 4).r 2).l 0).l 1).r 3).l 1).r 4).l 0).r 4).r 1).l 2).l 0).r 3).r 4).l 2).l 1).r 0).ok :=
  Job.join _ 3 check_llllllrrlrrrllrlrlrrllrrllrl check_llllllrrlrrrllrlrlrrllrrllrr

theorem check_llllllrrlrrrllrlrlrrllrrll : (((((((((((((((((((((((((((curveJob true).l 0).l 2).l 1).l 2).l 0).l 1).r 0).r 1).l 3).r 3).r 4).r 2).l 0).l 1).r 3).l 1).r 4).l 0).r 4).r 1).l 2).l 0).r 3).r 4).l 2).l 1).ok :=
  Job.join _ 0 check_llllllrrlrrrllrlrlrrllrrlll check_llllllrrlrrrllrlrlrrllrrllr

theorem check_llllllrrlrrrllrlrlrrllrrlrl : ((((((((((((((((((((((((((((curveJob true).l 0).l 2).l 1).l 2).l 0).l 1).r 0).r 1).l 3).r 3).r 4).r 2).l 0).l 1).r 3).l 1).r 4).l 0).r 4).r 1).l 2).l 0).r 3).r 4).l 2).r 1).l 3).ok := by
  apply Job.checked _ 18 0x842081414c6300263180122106084031150840529209094904531883080a6400653208308043095084202108c0831888018c131820418200a101008652810841129088a84a482180a5021004a524009052a40011061298c131108488c0318241046012108204a5098c1318c1011094904542009490430810548046300c600026304c6080841890541904488c91104529428314862086309904294012942100c4008d052a10820463114a0280a5004a008108098c1318c4081064002031886304c60900832006300263048200508420810804831806218c0318200a0c1318062040242101080830a10129405098c600508200c6018c0098c6004863208100466400c6020011950808d03008a5020a509425284084a521008c6010682a0c1320041880229425020c630026218c0310c601005284a03200822083008611a0a8420212a1082046118808418c011900410284040242088404241848842081294250210118402
  decide +kernel

theorem check_llllllrrlrrrllrlrlrrllrrlrr : ((((((((((((((((((((((((((((curveJob true).l 0).l 2).l 1).l 2).l 0).l 1).r 0).r 1).l 3).r 3).r 4).r 2).l 0).l 1).r 3).l 1).r 4).l 0).r 4).r 1).l 2).l 0).r 3).r 4).l 2).r 1).r 3).ok := by
  apply Job.checked _ 10 0x5284a5014a42802528405280a429405184a5014a428020094a0280a501461194a508405280a029405204a509483294202942518c82294a12904528463
  decide +kernel

theorem check_llllllrrlrrrllrlrlrrllrrlr : (((((((((((((((((((((((((((curveJob true).l 0).l 2).l 1).l 2).l 0).l 1).r 0).r 1).l 3).r 3).r 4).r 2).l 0).l 1).r 3).l 1).r 4).l 0).r 4).r 1).l 2).l 0).r 3).r 4).l 2).r 1).ok :=
  Job.join _ 3 check_llllllrrlrrrllrlrlrrllrrlrl check_llllllrrlrrrllrlrlrrllrrlrr

theorem check_llllllrrlrrrllrlrlrrllrrl : ((((((((((((((((((((((((((curveJob true).l 0).l 2).l 1).l 2).l 0).l 1).r 0).r 1).l 3).r 3).r 4).r 2).l 0).l 1).r 3).l 1).r 4).l 0).r 4).r 1).l 2).l 0).r 3).r 4).l 2).ok :=
  Job.join _ 1 check_llllllrrlrrrllrlrlrrllrrll check_llllllrrlrrrllrlrlrrllrrlr

theorem check_llllllrrlrrrllrlrlrrllrrr : ((((((((((((((((((((((((((curveJob true).l 0).l 2).l 1).l 2).l 0).l 1).r 0).r 1).l 3).r 3).r 4).r 2).l 0).l 1).r 3).l 1).r 4).l 0).r 4).r 1).l 2).l 0).r 3).r 4).r 2).ok := by
  apply Job.checked _ 2 0x842021
  decide +kernel

theorem check_llllllrrlrrrllrlrlrrllrr : (((((((((((((((((((((((((curveJob true).l 0).l 2).l 1).l 2).l 0).l 1).r 0).r 1).l 3).r 3).r 4).r 2).l 0).l 1).r 3).l 1).r 4).l 0).r 4).r 1).l 2).l 0).r 3).r 4).ok :=
  Job.join _ 2 check_llllllrrlrrrllrlrlrrllrrl check_llllllrrlrrrllrlrlrrllrrr

theorem check_llllllrrlrrrllrlrlrrllr : ((((((((((((((((((((((((curveJob true).l 0).l 2).l 1).l 2).l 0).l 1).r 0).r 1).l 3).r 3).r 4).r 2).l 0).l 1).r 3).l 1).r 4).l 0).r 4).r 1).l 2).l 0).r 3).ok :=
  Job.join _ 4 check_llllllrrlrrrllrlrlrrllrl check_llllllrrlrrrllrlrlrrllrr

theorem check_llllllrrlrrrllrlrlrrll : (((((((((((((((((((((((curveJob true).l 0).l 2).l 1).l 2).l 0).l 1).r 0).r 1).l 3).r 3).r 4).r 2).l 0).l 1).r 3).l 1).r 4).l 0).r 4).r 1).l 2).l 0).ok :=
  Job.join _ 3 check_llllllrrlrrrllrlrlrrlll check_llllllrrlrrrllrlrlrrllr

theorem check_llllllrrlrrrllrlrlrrlrl : ((((((((((((((((((((((((curveJob true).l 0).l 2).l 1).l 2).l 0).l 1).r 0).r 1).l 3).r 3).r 4).r 2).l 0).l 1).r 3).l 1).r 4).l 0).r 4).r 1).l 2).r 0).l 3).ok := by
  apply Job.checked _ 8 0x2101421080a101201084040412104420882210441020081080a10122108410424202820404
  decide +kernel

theorem check_llllllrrlrrrllrlrlrrlrrllll : ((((((((((((((((((((((((((((curveJob true).l 0).l 2).l 1).l 2).l 0).l 1).r 0).r 1).l 3).r 3).r 4).r 2).l 0).l 1).r 3).l 1).r 4).l 0).r 4).r 1).l 2).r 0).r 3).l 4).l 2).l 0).l 3).ok := by
  apply Job.checked _ 13 0x84010802001318c1221224244848801021294840848909100024192600522114a03180620cc300406304c60910912100488263180432446411220802029425014a1098a9104c60988041846218c041844004c530808308c600024198c03200418022421000a1080052948402425213252108048321220990910402000c630088488c62040848909101091212231021014a1280a5084c6018c0098c020cc800c011110840088405080a10408408405052850340c41018c1318c1090a50940528426304c630404198c4180a501426300c431826204c609886304c4080c609886304c4014a13180620c201a0c640008208603182631820214a129421318c1018c03188120cc620c05284c6218c60102831822294261840530ca61810531803104083180630402318062150300483419004110410c0112101420204202042101110c630406300c620485284a0294213182620cc3014a0284c6098c1019080048332003014c620cc620cc6218c131884004a5098c4194a13180620c202942831806320000890802024181080a08308881
  decide +kernel

theorem check_llllllrrlrrrllrlrlrrlrrlllr : ((((((((((((((((((((((((((((curveJob true).l 0).l 2).l 1).l 2).l 0).l 1).r 0).r 1).l 3).r 3).r 4).r 2).l 0).l 1).r 3).l 1).r 4).l 0).r 4).r 1).l 2).r 0).r 3).l 4).l 2).l 0).r 3).ok := by
  apply Job.checked _ 7 0x5290a3294a428c4029485280a4014a0290612940529005290a520023294a1014a129420014a028c65284a32942518085290a508c61
  decide +kernel

theorem check_llllllrrlrrrllrlrlrrlrrlll : (((((((((((((((((((((((((((curveJob true).l 0).l 2).l 1).l 2).l 0).l 1).r 0).r 1).l 3).r 3).r 4).r 2).l 0).l 1).r 3).l 1).r 4).l 0).r 4).r 1).l 2).r 0).r 3).l 4).l 2).l 0).ok :=
  Job.join _ 3 check_llllllrrlrrrllrlrlrrlrrllll check_llllllrrlrrrllrlrlrrlrrlllr

theorem check_llllllrrlrrrllrlrlrrlrrllr : (((((((((((((((((((((((((((curveJob true).l 0).l 2).l 1).l 2).l 0).l 1).r 0).r 1).l 3).r 3).r 4).r 2).l 0).l 1).r 3).l 1).r 4).l 0).r 4).r 1).l 2).r 0).r 3).l 4).l 2).r 0).ok := by
  apply Job.checked _ 9 0x5298c4194c620c2329425194a531063294212942508060318c1218c431881318c4018c62002400ca632420194a528423294a149401184054a4263052900403294a508465294252842308086318243182631820218c830880318c60900120061
  decide +kernel

theorem check_llllllrrlrrrllrlrlrrlrrll : ((((((((((((((((((((((((((curveJob true).l 0).l 2).l 1).l 2).l 0).l 1).r 0).r 1).l 3).r 3).r 4).r 2).l 0).l 1).r 3).l 1).r 4).l 0).r 4).r 1).l 2).r 0).r 3).l 4).l 2).ok :=
  Job.join _ 0 check_llllllrrlrrrllrlrlrrlrrlll check_llllllrrlrrrllrlrlrrlrrllr

theorem check_llllllrrlrrrllrlrlrrlrrlr : ((((((((((((((((((((((((((curveJob true).l 0).l 2).l 1).l 2).l 0).l 1).r 0).r 1).l 3).r 3).r 4).r 2).l 0).l 1).r 3).l 1).r 4).l 0).r 4).r 1).l 2).r 0).r 3).l 4).r 2).ok := by
  apply Job.checked _ 4 0x14a828400420a10a10808400
  decide +kernel

theorem check_llllllrrlrrrllrlrlrrlrrl : (((((((((((((((((((((((((curveJob true).l 0).l 2).l 1).l 2).l 0).l 1).r 0).r 1).l 3).r 3).r 4).r 2).l 0).l 1).r 3).l 1).r 4).l 0).r 4).r 1).l 2).r 0).r 3).l 4).ok :=
  Job.join _ 2 check_llllllrrlrrrllrlrlrrlrrll check_llllllrrlrrrllrlrlrrlrrlr

theorem check_llllllrrlrrrllrlrlrrlrrrllll : (((((((((((((((((((((((((((((curveJob true).l 0).l 2).l 1).l 2).l 0).l 1).r 0).r 1).l 3).r 3).r 4).r 2).l 0).l 1).r 3).l 1).r 4).l 0).r 4).r 1).l 2).r 0).r 3).r 4).l 0).l 2).l 3).l 1).ok := by
  apply Job.checked _ 15 0x6304c6084c6098c608086318043188631020081082210800408410a82a0611a060094a0318c0218c6210a631061294264184431826298412106000ca8308c6210a5098c6090c630086304c6304042006018506220c031881320c2218c62002400ca50a0c0320c2210a5098c03188429426310c6218c40906018106018c608085318063108531883318c4204a5094a10800300468318283182020108098c6200c6418440040418440318c1218c431881294263180419860018c6090a5098c419865284c620cc3080284200129428401041a0612940631804319061100429405094a1018c43180631020418c111060194c63100830906118c120085284c63040831822218c13182020c03098c13180641841080c6018c009065284c630085284c630483014a1418c608046300c608088318263048220c063182429426300c621060294a02942141486310c601880318c0090431802331826304c43180830881020c6020c0318000888308804
  decide +kernel

theorem check_llllllrrlrrrllrlrlrrlrrrlllr : (((((((((((((((((((((((((((((curveJob true).l 0).l 2).l 1).l 2).l 0).l 1).r 0).r 1).l 3).r 3).r 4).r 2).l 0).l 1).r 3).l 1).r 4).l 0).r 4).r 1).l 2).r 0).r 3).r 4).l 0).l 2).l 3).r 1).ok := by
  apply Job.checked _ 14 0x8308c6098c1200c6098c1320c209001418c1424463010911020118c4418c6080c6218c60102410024418c442524100a501426318801986129425094c9121220090830508400204a48210466304c63042418048404a509426304c6304041a0c4194a131826304c530824018c129426310600a0c6220c148802320c2220c602445318830880120cc630406310c620483008284252920045280a102122280a5004a5080283244631801009094a42042446488201046831882318c40806242005284a02942131886418440a0c6400294844242006301223188530c011040849520098a232440008c6310084980630026300820048331828308c600406300c60048310480
  decide +kernel

theorem check_llllllrrlrrrllrlrlrrlrrrlll : ((((((((((((((((((((((((((((curveJob true).l 0).l 2).l 1).l 2).l 0).l 1).r 0).r 1).l 3).r 3).r 4).r 2).l 0).l 1).r 3).l 1).r 4).l 0).r 4).r 1).l 2).r 0).r 3).r 4).l 0).l 2).l 3).ok :=
  Job.join _ 1 check_llllllrrlrrrllrlrlrrlrrrllll check_llllllrrlrrrllrlrlrrlrrrlllr

theorem check_llllllrrlrrrllrlrlrrlrrrllr : ((((((((((((((((((((((((((((curveJob true).l 0).l 2).l 1).l 2).l 0).l 1).r 0).r 1).l 3).r 3).r 4).r 2).l 0).l 1).r 3).l 1).r 4).l 0).r 4).r 1).l 2).r 0).r 3).r 4).l 0).l 2).r 3).ok := by
  apply Job.checked _ 9 0x14a1294a1010a509465284a329485184052944128ca50146518480294052902529420294a209003294a1014a128c85290a528885180a501465190a529424014a4194a1294202940320405290a5204a5094652946220061
  decide +kernel

theorem check_llllllrrlrrrllrlrlrrlrrrll : (((((((((((((((((((((((((((curveJob true).l 0).l 2).l 1).l 2).l 0).l 1).r 0).r 1).l 3).r 3).r 4).r 2).l 0).l 1).r 3).l 1).r 4).l 0).r 4).r 1).l 2).r 0).r 3).r 4).l 0).l 2).ok :=
  Job.join _ 3 check_llllllrrlrrrllrlrlrrlrrrlll check_llllllrrlrrrllrlrlrrlrrrllr

theorem check_llllllrrlrrrllrlrlrrlrrrlr : (((((((((((((((((((((((((((curveJob true).l 0).l 2).l 1).l 2).l 0).l 1).r 0).r 1).l 3).r 3).r 4).r 2).l 0).l 1).r 3).l 1).r 4).l 0).r 4).r 1).l 2).r 0).r 3).r 4).l 0).r 2).ok := by
  apply Job.checked _ 3 0x5284a329423
  decide +kernel

theorem check_llllllrrlrrrllrlrlrrlrrrl : ((((((((((((((((((((((((((curveJob true).l 0).l 2).l 1).l 2).l 0).l 1).r 0).r 1).l 3).r 3).r 4).r 2).l 0).l 1).r 3).l 1).r 4).l 0).r 4).r 1).l 2).r 0).r 3).r 4).l 0).ok :=
  Job.join _ 2 check_llllllrrlrrrllrlrlrrlrrrll check_llllllrrlrrrllrlrlrrlrrrlr

theorem check_llllllrrlrrrllrlrlrrlrrrr : ((((((((((((((((((((((((((curveJob true).l 0).l 2).l 1).l 2).l 0).l 1).r 0).r 1).l 3).r 3).r 4).r 2).l 0).l 1).r 3).l 1).r 4).l 0).r 4).r 1).l 2).r 0).r 3).r 4).r 0).ok := by
  apply Job.checked _ 9 0x5280a63112620465284a631824194a1284030152948403294a508465494092802308026304c6098c60808032426304c63040400462
  decide +kernel

theorem check_llllllrrlrrrllrlrlrrlrrr : (((((((((((((((((((((((((curveJob true).l 0).l 2).l 1).l 2).l 0).l 1).r 0).r 1).l 3).r 3).r 4).r 2).l 0).l 1).r 3).l 1).r 4).l 0).r 4).r 1).l 2).r 0).r 3).r 4).ok :=
  Job.join _ 0 check_llllllrrlrrrllrlrlrrlrrrl check_llllllrrlrrrllrlrlrrlrrrr

theorem check_llllllrrlrrrllrlrlrrlrr : ((((((((((((((((((((((((curveJob true).l 0).l 2).l 1).l 2).l 0).l 1).r 0).r 1).l 3).r 3).r 4).r 2).l 0).l 1).r 3).l 1).r 4).l 0).r 4).r 1).l 2).r 0).r 3).ok :=
  Job.join _ 4 check_llllllrrlrrrllrlrlrrlrrl check_llllllrrlrrrllrlrlrrlrrr

theorem check_llllllrrlrrrllrlrlrrlr : (((((((((((((((((((((((curveJob true).l 0).l 2).l 1).l 2).l 0).l 1).r 0).r 1).l 3).r 3).r 4).r 2).l 0).l 1).r 3).l 1).r 4).l 0).r 4).r 1).l 2).r 0).ok :=
  Job.join _ 3 check_llllllrrlrrrllrlrlrrlrl check_llllllrrlrrrllrlrlrrlrr

theorem check_llllllrrlrrrllrlrlrrl : ((((((((((((((((((((((curveJob true).l 0).l 2).l 1).l 2).l 0).l 1).r 0).r 1).l 3).r 3).r 4).r 2).l 0).l 1).r 3).l 1).r 4).l 0).r 4).r 1).l 2).ok :=
  Job.join _ 0 check_llllllrrlrrrllrlrlrrll check_llllllrrlrrrllrlrlrrlr

theorem check_llllllrrlrrrllrlrlrrr : ((((((((((((((((((((((curveJob true).l 0).l 2).l 1).l 2).l 0).l 1).r 0).r 1).l 3).r 3).r 4).r 2).l 0).l 1).r 3).l 1).r 4).l 0).r 4).r 1).r 2).ok := by
  apply Job.checked _ 2 0x82a001
  decide +kernel

theorem check_llllllrrlrrrllrlrlrr : (((((((((((((((((((((curveJob true).l 0).l 2).l 1).l 2).l 0).l 1).r 0).r 1).l 3).r 3).r 4).r 2).l 0).l 1).r 3).l 1).r 4).l 0).r 4).r 1).ok :=
  Job.join _ 2 check_llllllrrlrrrllrlrlrrl check_llllllrrlrrrllrlrlrrr

theorem check_llllllrrlrrrllrlrlr : ((((((((((((((((((((curveJob true).l 0).l 2).l 1).l 2).l 0).l 1).r 0).r 1).l 3).r 3).r 4).r 2).l 0).l 1).r 3).l 1).r 4).l 0).r 4).ok :=
  Job.join _ 1 check_llllllrrlrrrllrlrlrl check_llllllrrlrrrllrlrlrr

theorem check_llllllrrlrrrllrlrl : (((((((((((((((((((curveJob true).l 0).l 2).l 1).l 2).l 0).l 1).r 0).r 1).l 3).r 3).r 4).r 2).l 0).l 1).r 3).l 1).r 4).l 0).ok :=
  Job.join _ 4 check_llllllrrlrrrllrlrll check_llllllrrlrrrllrlrlr

theorem check_llllllrrlrrrllrlrr : (((((((((((((((((((curveJob true).l 0).l 2).l 1).l 2).l 0).l 1).r 0).r 1).l 3).r 3).r 4).r 2).l 0).l 1).r 3).l 1).r 4).r 0).ok := by
  apply Job.checked _ 15 0x14a0294a0024a14a425080a1498c422529480040a52948404094a0080002a0a142084014a9025210142632424298c4198653188330c204a4253188330d294a420004012940548129024202840142023018c4320c0205032a4a1004c6098c1214a1318263182020cc620c06484c6484042942631820318863102419906010600a1011a4a14a425080a6310c630489310201a0c41a069285250a520484000802020804
  decide +kernel

theorem check_llllllrrlrrrllrlr : ((((((((((((((((((curveJob true).l 0).l 2).l 1).l 2).l 0).l 1).r 0).r 1).l 3).r 3).r 4).r 2).l 0).l 1).r 3).l 1).r 4).ok :=
  Job.join _ 0 check_llllllrrlrrrllrlrl check_llllllrrlrrrllrlrr

theorem check_llllllrrlrrrllrl : (((((((((((((((((curveJob true).l 0).l 2).l 1).l 2).l 0).l 1).r 0).r 1).l 3).r 3).r 4).r 2).l 0).l 1).r 3).l 1).ok :=
  Job.join _ 4 check_llllllrrlrrrllrll check_llllllrrlrrrllrlr

end StatePeaks.Proof.PlanarProof.FarRangeTree
