module

public import PeakReview.Proofs.MixedTrace

/-! Mixed root 4, leaves 1 through 19660 of the proposed subdivision.
The unsigned trace checks both children even if an earlier guard could have closed their parent. -/

@[expose] public section

namespace StatePeaks.Proof.Mesh.Fast.M4

set_option maxHeartbeats 40000000
set_option maxRecDepth 32768

def start := Work.root 4

theorem part_llllll : start.l.l.l.l.l.l.ok := by
  apply Work.checked _ 0x1ce39c397383c6cd86ce366c13578bc46b7321ba374376691bb3481795ca3d8ae650d9ab51b66536656cd282359b35a1b3366b41ad8e974e81cce6399cc26b7263725bb348c3a9ab5a0d995d4e4a678f0f1e0ad69ad14c6ad533c655ad34a610
  decide +kernel

theorem part_lllllrll : start.l.l.l.l.l.r.l.l.ok := by
  apply Work.checked _ 0x74d2bad35a1c4e9d46e870dce26e19ab2a6cab5a698764ec8ec783b0ec9d91d8ec1d83656ca56ad94a56cad4ad95a94a1ad365b2471ccce52d536530
  decide +kernel

theorem part_lllllrlrll : start.l.l.l.l.l.r.l.r.l.l.ok := by
  apply Work.checked _ 0x1aae5e24d5aa8ce9cad4b699470
  decide +kernel

theorem part_lllllrlrlrl : start.l.l.l.l.l.r.l.r.l.r.l.ok := by
  apply Work.checked _ 0x7f2b94795d8a0af953d2a143e97262ec47a2c7ab51d5a82bd5a8ead414f5a3ad057b1d6829ad2e6c6cd85cd8e6c24dab522d696d8db0b67126d5a911eb50af5a3a14d6b45b62d9b173226cd5a975216b4b4d9b1cd85b6370974b48d9ab52d5086b4d9b0d69b360ec760cd9b1d835a6cd86b4d9b0763b066cd8ec0d956ca955b2ad52a8ea75a199b3b06b4d9b0e9b60ec783366c7606ad592ab655b2a5ab52541d5a8ead43617a7582b94d6ac9b5163d638574a6ae716968d6ab0ba9c4356a6b4d9b06e866cd8ec1ab661aacaa9ad366c356cd0ec760cd9b1d83a9c6c66b4e0d56a5aa55aa83aa7561b083aeb40
  decide +kernel

theorem part_lllllrlrlrrl : start.l.l.l.l.l.r.l.r.l.r.r.l.ok := by
  apply Work.checked _ 0x6
  decide +kernel

theorem part_lllllrlrlrrrll : start.l.l.l.l.l.r.l.r.l.r.r.r.l.l.ok := by
  apply Work.checked _ 0x7668eb4d8366ad1b3656ca0ceb475a6c1b3568d9b2b6506366d1b1ad8d86cdc36c36c6e06b3c61ab568d8d9b0d6b1b1b360d86b4d635a46ccd371c72358da6c6c6b318d59ac83b3658da1d366ac19d696c9b0ec366cad51b6831ae34d69b1b1b360d9b86d68dc39ad80e99ab35874e8e6d0366c6cb4e398d9c1ab435a6ccd98735a1ad2e90d9b61b1b8c6d8dc36706cd358d9b18734d35986b35a36366c366c6c3598e6c6cc61acd6368d696a0366c6cd856cd8d9b0a6cad94ab95a951d3a2b66c73853aa55b2b94ba4a0eb475a13b1d5a1ad4d9ab419b26ad4d3666935a354758cd6b1c33c9359a6b1ad1b334cd46b586ad4c1ad366c2b53555366c6d15ca9acb52b50753a88
  decide +kernel

theorem part_lllllrlrlrrrlr : start.l.l.l.l.l.r.l.r.l.r.r.r.l.r.ok := by
  apply Work.checked _ 0x1d68eb42ea7513ad36875a741756a3ab5a08
  decide +kernel

theorem part_lllllrlrlrrrl : start.l.l.l.l.l.r.l.r.l.r.r.r.l.ok :=
  Work.join start.l.l.l.l.l.r.l.r.l.r.r.r.l (by decide +kernel) part_lllllrlrlrrrll part_lllllrlrlrrrlr

theorem part_lllllrlrlrrrr : start.l.l.l.l.l.r.l.r.l.r.r.r.r.ok := by
  apply Work.checked _ 0x7ad0b93d45c8f5a6b41727ab42e4356a6d2eb31365d21ab5359ac6cd8675a6cd826ccd69c33ad3841d3ad0e9d682f31e6136669a6ad3619acd58c3ad47a8674bac70c6cd4e6b0ea750e7135a6b46d1ab4d5a3706a06763ec2bc943d98eb35817627ae360bb11b33366731ae46cd0f0e738b94d87835b33471b598e07acd6683393d66b0e19d23719ac78cd721b34e6c366731b8f0369d86b98d9b40758e35a6b46d81d63716ac78e35c83e56a3a81ab356368d99b3872e46cce635c86b3671ac0e5ad383972b4e59a3687a70026ab5365c9ac6b0e719a729acd6339b4635a0cea751ea33b1394dac66d386a3c965cb56a6c3a3b2743a5810
  decide +kernel

theorem part_lllllrlrlrrr : start.l.l.l.l.l.r.l.r.l.r.r.r.ok :=
  Work.join start.l.l.l.l.l.r.l.r.l.r.r.r (by decide +kernel) part_lllllrlrlrrrl part_lllllrlrlrrrr

theorem part_lllllrlrlrr : start.l.l.l.l.l.r.l.r.l.r.r.ok :=
  Work.join start.l.l.l.l.l.r.l.r.l.r.r (by decide +kernel) part_lllllrlrlrrl part_lllllrlrlrrr

theorem part_lllllrlrlr : start.l.l.l.l.l.r.l.r.l.r.ok :=
  Work.join start.l.l.l.l.l.r.l.r.l.r (by decide +kernel) part_lllllrlrlrl part_lllllrlrlrr

theorem part_lllllrlrl : start.l.l.l.l.l.r.l.r.l.ok :=
  Work.join start.l.l.l.l.l.r.l.r.l (by decide +kernel) part_lllllrlrll part_lllllrlrlr

theorem part_lllllrlrr : start.l.l.l.l.l.r.l.r.r.ok := by
  apply Work.checked _ 0x6b358d6d8a6cdb8960d6d29b3635972a6c0
  decide +kernel

theorem part_lllllrlr : start.l.l.l.l.l.r.l.r.ok :=
  Work.join start.l.l.l.l.l.r.l.r (by decide +kernel) part_lllllrlrl part_lllllrlrr

theorem part_lllllrl : start.l.l.l.l.l.r.l.ok :=
  Work.join start.l.l.l.l.l.r.l (by decide +kernel) part_lllllrll part_lllllrlr

theorem part_lllllrrllll : start.l.l.l.l.l.r.r.l.l.l.l.ok := by
  apply Work.checked _ 0x1b4d8cb64d9a6b4666cc3596c9b339c2d90e6d6990d56ca6cad946ab54d996cc8736a838d95a9b2b51ab4d365a68535a9ad68d56a1e91b98c6ad4cd65ab1b34b590d9b541ab69a3364e669a86b4d358f17a26a35a66b1b34b6693664d606b4b5a4d9c5b323665b326cad50d569a6ab54e55aa06ccc6ccb4dc58e5a6a6a8a365a6d2d1ad31b65a3a6cb41ab54d56b235a98dad1b066b2d64d54a6cad4d9934d5a9aa68d4d6950
  decide +kernel

theorem part_lllllrrlllr : start.l.l.l.l.l.r.r.l.l.l.r.ok := by
  apply Work.checked _ 0x1b34d34d9a6d638335966b34d584d9c5b3a235569ad0d56a6ab544d9a7386b4d866acd8da6c2732e991b34d66c33a6d135a6b41b34d9b0b5a4d9996cd323965aa6ad5033569ad6986c66ad349ab1ab4b926b6358b5353659a8d596d326c9aad34135969b1ad361b269aad4c8d56a6b51b1b25ad32a4
  decide +kernel

theorem part_lllllrrlll : start.l.l.l.l.l.r.r.l.l.l.ok :=
  Work.join start.l.l.l.l.l.r.r.l.l.l (by decide +kernel) part_lllllrrllll part_lllllrrlllr

theorem part_lllllrrllrlll : start.l.l.l.l.l.r.r.l.l.r.l.l.l.ok := by
  apply Work.checked _ 0x1b6ad459cc9d43655b2a6b469b326ab528
  decide +kernel

theorem part_lllllrrllrllrll : start.l.l.l.l.l.r.r.l.l.r.l.l.r.l.l.ok := by
  apply Work.checked _ 0x7ba934d86ccc3d54394baccd5a760e66cd81ec1d34e9a399b0f0796a2c6ad4b64d6c671b36330f50d5678aad54472b995b3438d96a751a1b3364d9b1b360d5b34356b44d9b1b23566cd0d56556356c6a6ad8d9a1cb91b3639c26cd91ab5356a36364d69a86ad5352ab56a950d696b484
  decide +kernel

theorem part_lllllrrllrllrlr : start.l.l.l.l.l.r.r.l.l.r.l.l.r.l.r.ok := by
  apply Work.checked _ 0x6ccb95cb1ca37a456b4cb666c36660e5c8d9a8f466ad46b4d68e9d0d9b1b361cce7019d3a35a6b50dd1b6831d3a35a354d69ac74d5a1b34d639c7380cd6ad46ad5a86d68dad061ad35a56b628cda5c9ad33366c5861ad2d9b13b3435a6b519a6cd698d983b3627646b568cd366d1b3035a9d46ad4dac06b358d66b436333656359b31ad366c1ad366c1b276364758cd3c6835ad26666ab1ad35356c6a35c8d939b2369c669cd035a6cad46b35681b3a746b43ad1d686b4d68d69ad00
  decide +kernel

theorem part_lllllrrllrllrl : start.l.l.l.l.l.r.r.l.l.r.l.l.r.l.ok :=
  Work.join start.l.l.l.l.l.r.r.l.l.r.l.l.r.l (by decide +kernel) part_lllllrrllrllrll part_lllllrrllrllrlr

theorem part_lllllrrllrllrr : start.l.l.l.l.l.r.r.l.l.r.l.l.r.r.ok := by
  apply Work.checked _ 0x1f74252dc6c6ce635c6ba159ad35a38cc1bb03e3c0f92e70e1e983c7386d2d4da5c8672c75a331ccb53b3835b30dd1872d33336355cc4d5a87a68ed343ab580
  decide +kernel

theorem part_lllllrrllrllr : start.l.l.l.l.l.r.r.l.l.r.l.l.r.ok :=
  Work.join start.l.l.l.l.l.r.r.l.l.r.l.l.r (by decide +kernel) part_lllllrrllrllrl part_lllllrrllrllrr

theorem part_lllllrrllrll : start.l.l.l.l.l.r.r.l.l.r.l.l.ok :=
  Work.join start.l.l.l.l.l.r.r.l.l.r.l.l (by decide +kernel) part_lllllrrllrlll part_lllllrrllrllr

theorem part_lllllrrllrlr : start.l.l.l.l.l.r.r.l.l.r.l.r.ok := by
  apply Work.checked _ 0x1f6a338b7c10f60ed3455daa36cd86e7038ee18f36366c1c6d69b0c35a6c6b358d9a1e1ccd1ab66c3c399a0760eb68cecc63b44e99aa613cead0b4d696c874c6a8
  decide +kernel

theorem part_lllllrrllrl : start.l.l.l.l.l.r.r.l.l.r.l.ok :=
  Work.join start.l.l.l.l.l.r.r.l.l.r.l (by decide +kernel) part_lllllrrllrll part_lllllrrllrlr

theorem part_lllllrrllrrl : start.l.l.l.l.l.r.r.l.l.r.r.l.ok := by
  apply Work.checked _ 0x1f323c9e44ea2dad29d9c6ce146d9c7144d55a6e474ce663663a5ca6b9c06b359ac1ad366b436b41acd8d3474d4f3439c366356a69ab1cb0d9986acd875a2b3969523656ca5ad2d35a5e235a3666b4d1ad835a66b4d686cd68723696d30d99d26b91ad1ab4d4d59a8d9b06b4da35a74369d0e9d186ad6335a6c0e99d30d9ad159d2b1ad35b0ad35c95a8435596b9a32f266b1b2d6365a86cd8365d1aae474d1d3930f919a6aa8d569aad51ad1cb9370d691aad3634d999a0e66c35a6cd856a6aaa9cb92ba6b453955d2842
  decide +kernel

theorem part_lllllrrllrrr : start.l.l.l.l.l.r.r.l.l.r.r.r.ok := by
  apply Work.checked _ 0x1d4f33232db34d346cb5a91acb653513b32d91d9a3991cea1a7673a1b18f8cd399cc6836669b31b62d93586b64d36635a9c9ad4e40dca6b3563669ad3580d96cd1aad46d4356a6b61b8cdc68d68da46b4d8d96c9acd6186b4d63719b8c6b1ad88d9b1ccb64d69b0d06d94db280eab2756cb31ce361ab659b0ec6c1d64ecd074d303564
  decide +kernel

theorem part_lllllrrllrr : start.l.l.l.l.l.r.r.l.l.r.r.ok :=
  Work.join start.l.l.l.l.l.r.r.l.l.r.r (by decide +kernel) part_lllllrrllrrl part_lllllrrllrrr

theorem part_lllllrrllr : start.l.l.l.l.l.r.r.l.l.r.ok :=
  Work.join start.l.l.l.l.l.r.r.l.l.r (by decide +kernel) part_lllllrrllrl part_lllllrrllrr

theorem part_lllllrrll : start.l.l.l.l.l.r.r.l.l.ok :=
  Work.join start.l.l.l.l.l.r.r.l.l (by decide +kernel) part_lllllrrlll part_lllllrrllr

theorem part_lllllrrlrlll : start.l.l.l.l.l.r.r.l.r.l.l.l.ok := by
  apply Work.checked _ 0x7a2b59ae1a74e83d2566b5335a9d0e58e9d0c3656ad53639c351acad356a9b1d8e86a6a0
  decide +kernel

theorem part_lllllrrlrllrl : start.l.l.l.l.l.r.r.l.r.l.l.r.l.ok := by
  apply Work.checked _ 0x74d7239c731b9a61adad1c0eb99a1b3699ae36ccc366c0366b631da0e674d73886cf40e669ad346ce3670d9b47606dac61d4d5cc9b2d906b66335b1ae7069ccb59b21cd8da839e4b4d96b2c06ae71a335ad4c35cc73074d358ecdd09cc9b536b42d0d69a6c7536693665a03b91acd35a639764871ad335a68d5a66ad39a0d6873598d8e986b5d293674874b56a4e391b2d93968d96c9b4b64396d692356a6ad1b2d93596c872ea90db0d966cb64c66e36e0ccd996cce24d99a6ab06cb365a63371b166b32e649b3634d66b1606b4356b4c66ab5c98c6ad91ae63699cc35a0d69ad16ad935a2d5a6ad69449acd6368d6d326cd352da646d40d56b2747380
  decide +kernel

theorem part_lllllrrlrllrr : start.l.l.l.l.l.r.r.l.r.l.l.r.r.ok := by
  apply Work.checked _ 0x1ad33b1e1635b3266cda35b4366c39723a0f2a6d33666c60ecc4e7199ccc6ad3968d6b0e70e35a9b1e81acb6397319ae981e9c366c0d5d32c66ab39726d1d268e1d2dac98749ca74e333a746635a35a5b26ba474e86c6b4b64d6c8f4361ad0d572cc746cb933699d2635a83d689ad83960
  decide +kernel

theorem part_lllllrrlrllr : start.l.l.l.l.l.r.r.l.r.l.l.r.ok :=
  Work.join start.l.l.l.l.l.r.r.l.r.l.l.r (by decide +kernel) part_lllllrrlrllrl part_lllllrrlrllrr

theorem part_lllllrrlrll : start.l.l.l.l.l.r.r.l.r.l.l.ok :=
  Work.join start.l.l.l.l.l.r.r.l.r.l.l (by decide +kernel) part_lllllrrlrlll part_lllllrrlrllr

theorem part_lllllrrlrlr : start.l.l.l.l.l.r.r.l.r.l.r.ok := by
  apply Work.checked _ 0x6ae5c8d9666e4dc8e60cd69ca4e94d96b4e1b4cda46ccd6a6d0e5b26d1ae4e066ad66c3666cc3666cb4d61b2d35365a6b0346ce9ac2d69ab510d6969b4ae662d86ad47626aad6694d95b38c8dac6d418e9d199b5a36b43c619cb4b3a69cd1b4c26ab551ab526d3356b1b0d69ad1b87368e0e369b587386cd6b0db063599ad35a361ad38e4d69b1b81c6b36393569a9b360c369ac66ccd9b09ab52d9641cb368ccd969ada469a356a356b24e657329ccb39961aad669355ab206356a6b35866d35a1a9ab54d6934d1b2cd94d4d5698d69ad0d4d5a9ab51c8e98355a9ad4ccda9924
  decide +kernel

theorem part_lllllrrlrl : start.l.l.l.l.l.r.r.l.r.l.ok :=
  Work.join start.l.l.l.l.l.r.r.l.r.l (by decide +kernel) part_lllllrrlrll part_lllllrrlrlr

theorem part_lllllrrlrrll : start.l.l.l.l.l.r.r.l.r.r.l.l.ok := by
  apply Work.checked _ 0x6d8b64f62764356b43639e19ce31f0cf1879c633b313ac5d921ab9c5ce23a5a9cdad0cf86d96c860d6d336335a6731879352d5a6c786cd8d635a6b43c01b61acd4dc5738cd1cb4d731683c0d5b4d8d69d35a0c6cd689d343ad278ab5ad24d53635a72b946f1e0de4336ad686ead818d999b5a36306d59ab0f1666acc6ad98d7256cc0756a6d43b381ce1ad4d9b1a6e38c68e5a6cb535a343ad2d61d9839c07a9aa5635560
  decide +kernel

theorem part_lllllrrlrrlrl : start.l.l.l.l.l.r.r.l.r.r.l.r.l.ok := by
  apply Work.checked _ 0x75a3e46975a26a6ab54d5cc8e5cc6ab646d1e4c6b5a8db0d65ad946b60d9b30ece1d06cad6b47468366b383ad24d6ac6b35a3acc3635ad31c68da1ae61d6482
  decide +kernel

theorem part_lllllrrlrrlrrl : start.l.l.l.l.l.r.r.l.r.r.l.r.r.l.ok := by
  apply Work.checked _ 0x6d934
  decide +kernel

theorem part_lllllrrlrrlrrrl : start.l.l.l.l.l.r.r.l.r.r.l.r.r.r.l.ok := by
  apply Work.checked _ 0x1b32d99395b389acd35a6b91b03b26ad9c6c0e98e69b2d6c98e8756c8d9726c684d669ad68738d9c3b3606cd8e63671b386cd835a6ce1acd635b01b3335b1c6cd83566b26b4d66c6cd80735b30ec9d90ea76641e4f23968d69b1a72d368e9b41b3366c6366b0db49d0d5acc6cd61d936c80de331ee1e1b07663b30ba9d51872e718db18d6c9b0d6c9b6274e43969cb1b33998d96c86b358d96c9b2d900db63365b4c721d364e666b3661ad6900dc75a85d68eb35826d2d3356a66b52709da38cead87618da71d4c6ce9c1a6ad535a355b2c6d0da9b1ab54d6a0e986b2d972680
  decide +kernel

theorem part_lllllrrlrrlrrrr : start.l.l.l.l.l.r.r.l.r.r.l.r.r.r.r.ok := by
  apply Work.checked _ 0x6d4d66b0d9b362d1cba366c66ce3033d6a13716a35c6b1ce3b0d9b1c73606e363a6c761cb3981b361db2d98765b20ec1ccb569a0
  decide +kernel

theorem part_lllllrrlrrlrrr : start.l.l.l.l.l.r.r.l.r.r.l.r.r.r.ok :=
  Work.join start.l.l.l.l.l.r.r.l.r.r.l.r.r.r (by decide +kernel) part_lllllrrlrrlrrrl part_lllllrrlrrlrrrr

theorem part_lllllrrlrrlrr : start.l.l.l.l.l.r.r.l.r.r.l.r.r.ok :=
  Work.join start.l.l.l.l.l.r.r.l.r.r.l.r.r (by decide +kernel) part_lllllrrlrrlrrl part_lllllrrlrrlrrr

theorem part_lllllrrlrrlr : start.l.l.l.l.l.r.r.l.r.r.l.r.ok :=
  Work.join start.l.l.l.l.l.r.r.l.r.r.l.r (by decide +kernel) part_lllllrrlrrlrl part_lllllrrlrrlrr

theorem part_lllllrrlrrl : start.l.l.l.l.l.r.r.l.r.r.l.ok :=
  Work.join start.l.l.l.l.l.r.r.l.r.r.l (by decide +kernel) part_lllllrrlrrll part_lllllrrlrrlr

theorem part_lllllrrlrrr : start.l.l.l.l.l.r.r.l.r.r.r.ok := by
  apply Work.checked _ 0x1de2f183e50cda74cc4fc974c61eb4bc4760761e5b5263c78671accf18e70f1e03ac0
  decide +kernel

theorem part_lllllrrlrr : start.l.l.l.l.l.r.r.l.r.r.ok :=
  Work.join start.l.l.l.l.l.r.r.l.r.r (by decide +kernel) part_lllllrrlrrl part_lllllrrlrrr

theorem part_lllllrrlr : start.l.l.l.l.l.r.r.l.r.ok :=
  Work.join start.l.l.l.l.l.r.r.l.r (by decide +kernel) part_lllllrrlrl part_lllllrrlrr

theorem part_lllllrrl : start.l.l.l.l.l.r.r.l.ok :=
  Work.join start.l.l.l.l.l.r.r.l (by decide +kernel) part_lllllrrll part_lllllrrlr

theorem part_lllllrrrlll : start.l.l.l.l.l.r.r.r.l.l.l.ok := by
  apply Work.checked _ 0x6ae568d9b16a6ce2d0d6a6ccb4d5a0d5aa6ab561d5356cb02d9366c5a6a6cd8ad1b4d8b4d6366c5686cd8b4d4d9568d9b169a9aab416cd8d9ac236c6c5b26d362d1b35a366c2e664d69b45b3621b362d93665a371b16c9b38b941ab355a3569e2b50d56cb46cb4d996a05b3750d9ba09ad35a2d395a35a6c568d9b1ad169b38a6b62b4366c5ce26b1ad1b4d8b66c4d68d682d9aad1acd568439ad1e1ba8e15cab358d9c5a6a6a369b350b5a9d11cad35a3665b26ad0d9b58356cb46cb365a1d4db282e6ad46e1cda3c1366c5ce26b1a9b34b669358d46ae64d4d4d6a616ad6356a20
  decide +kernel

theorem part_lllllrrrllrlllll : start.l.l.l.l.l.r.r.r.l.l.r.l.l.l.l.l.ok := by
  apply Work.checked _ 0x1d95ca73c3628d95b29b2b6651b2b653d87c15ec3d0a0
  decide +kernel

theorem part_lllllrrrllrllllrllll : start.l.l.l.l.l.r.r.r.l.l.r.l.l.l.l.r.l.l.l.l.ok := by
  apply Work.checked _ 0x1d2e70d8ecc4d5a9b361ad361d88e6c7360d6a760d9a69b326b4cd98d46d39acd0db31b606d3b0366a6c6ccd999a360d69ce36364d9a686cd3661355a7334cd9a46ad359a1ad535a86b535a2365a6cb46ccb64d99c6cd06cb66c3996cce4366c6cd86ad8d5b01ab535a356a6ad4356a6b46ad4d5a80d6a6b346da39c1d386cc73358d8d1b334d63366626ab4d3598d56a35691e32d2e66c5b24d9b1b15ca9aad4b5690d5a6ab51ab35680
  decide +kernel

theorem part_lllllrrrllrllllrlllr : start.l.l.l.l.l.r.r.r.l.l.r.l.l.l.l.r.l.l.l.r.ok := by
  apply Work.checked _ 0x72b58d4d339b18d96c9b34d9a1ad8d6c1d689ce33473639b036669a9acd8d63646d4e391b536a39ad1cd60db3603566ad46b334d66668da8359ad1b34e668da84e5c9ad1a9aa356a6cb646ad68d96cd81ab5a365b360d99b26cd8d9b01cce63668359a6b1b4da39869acd3531b334a6a9cd8cad9b194d9b195aac88
  decide +kernel

theorem part_lllllrrrllrllllrlll : start.l.l.l.l.l.r.r.r.l.l.r.l.l.l.l.r.l.l.l.ok :=
  Work.join start.l.l.l.l.l.r.r.r.l.l.r.l.l.l.l.r.l.l.l (by decide +kernel) part_lllllrrrllrllllrllll part_lllllrrrllrllllrlllr

theorem part_lllllrrrllrllllrllrll : start.l.l.l.l.l.r.r.r.l.l.r.l.l.l.l.r.l.l.r.l.l.ok := by
  apply Work.checked _ 0x6ad4d66cc366c366366c663668d5a9ccd1ad361b61b35a8e70f06b34366d1b86cc6d8d8e61ab1cccd361b38e4db1ce0d99cc353666c60d969a6a6cccd34d661ab335365683666a69e33353473334cd4d9b19a69ac86ab54d5aa0
  decide +kernel

theorem part_lllllrrrllrllllrllrlr : start.l.l.l.l.l.r.r.r.l.l.r.l.l.l.l.r.l.l.r.l.r.ok := by
  apply Work.checked _ 0x74d56ad0e7660dad87a0ce71a6359b1ad361b363671b306b3668dad06c6d636b439c30d9a71b34e1ad8e8e9c1acd35a6c3666cc1acd36635a6b1acd60d6b46cd81cd86f237590dd1ba0f07336399b0d66c6b46cd836669ad386ccd8366b0d66b1b2d365b06b58d6b07603a59a6cda74363663a7186b5872d8cec6369748d9b1ad869b3635b06cd8cdb1c0d9a6ccd603566ce3346b51b3634cd4d9b1b19ce23566cd06b58e3596b31b50355b29b32d991d4cd96cd86b581b4b56a70d6b58c0
  decide +kernel

theorem part_lllllrrrllrllllrllrl : start.l.l.l.l.l.r.r.r.l.l.r.l.l.l.l.r.l.l.r.l.ok :=
  Work.join start.l.l.l.l.l.r.r.r.l.l.r.l.l.l.l.r.l.l.r.l (by decide +kernel) part_lllllrrrllrllllrllrll part_lllllrrrllrllllrllrlr

theorem part_lllllrrrllrllllrllrr : start.l.l.l.l.l.r.r.r.l.l.r.l.l.l.l.r.l.l.r.r.ok := by
  apply Work.checked _ 0x1cd5b0dd0ec6cb66873ac0d9c6d68f039c6738e60d6b1b336686d8d66cd06cd68db06d368da6d0e6720d99c9ad1cb935a1ad358e5a1ae6363663671cc35a6d1b361b363660e669b3346ce36606cd359ac72d3586b4c1ba8dd0cdda46ed21b8dc06ccd668d99acd83666b346b60d6a6d46d3835a9ad46b358d66b06ccda6c03666e31b46b61b36c36366399cc6c1ccce634ec66731b339835a66cd31b38d9b073337300e5c9b2d1b2e4d5a1b58e5a8356a6cb646cb5365b21d3b2356b46cb66c06b535a8e6c0d69ad1ce1b3631a6b4d63668da6d1ce0d1ad334d9c634d9a6cd86b186b2d5356a1b334cd9b19b18e66699b3633630d69ac0
  decide +kernel

theorem part_lllllrrrllrllllrllr : start.l.l.l.l.l.r.r.r.l.l.r.l.l.l.l.r.l.l.r.ok :=
  Work.join start.l.l.l.l.l.r.r.r.l.l.r.l.l.l.l.r.l.l.r (by decide +kernel) part_lllllrrrllrllllrllrl part_lllllrrrllrllllrllrr

theorem part_lllllrrrllrllllrll : start.l.l.l.l.l.r.r.r.l.l.r.l.l.l.l.r.l.l.ok :=
  Work.join start.l.l.l.l.l.r.r.r.l.l.r.l.l.l.l.r.l.l (by decide +kernel) part_lllllrrrllrllllrlll part_lllllrrrllrllllrllr

theorem part_lllllrrrllrllllrlrll : start.l.l.l.l.l.r.r.r.l.l.r.l.l.l.l.r.l.r.l.l.ok := by
  apply Work.checked _ 0x1d68d9b0e6c3a6cc6c371e1ce1b872e635a35a6369b06b635a366c6d60738d8d8d5a6ac7360d9a6a6cd8d80d9b16ccd89ad6c6c6b46b486cd2d669356ccd34d660399ce199a9acd6c333586b4ccd4d6999a86cd334e71c99b2399a6cd0d69aad1ad35a03a7662d9b2475d233ab5a461ad5355aa36a746ad4da80d996acd9b0d6cc361ad4dab50e707362cd4d636966a6c3665a69acc6ab4b5981b963ad4668d59b346ab5a80
  decide +kernel

theorem part_lllllrrrllrllllrlrlr : start.l.l.l.l.l.r.r.r.l.l.r.l.l.l.l.r.l.r.l.r.ok := by
  apply Work.checked _ 0x1e69b0d366c6cd86cb666cc6cd80e9b361ae9ad036cad6b1ad6075a6d3a03571d631cec6c1d64eb30373471b31ccd1b363986d33935a39687633a63568d9b61b61b636c1adb0d6d01b334d97272d1cb4e5a1cb4e5a35a074d68ea72b50d63a9ad1d64d996cc874e5a3a6b406b4cda4d6673361ab435b346b59a1b663a0d5a9acd986d68e66c1b36356b1ad807334d539a74d30d8dad1b1b361ce334e6c6cc0d5ad2759a3661b58ce4db3600db31726cd8b46d4b9355a1b2e4d568db16c83969ad1cb4d7886cb5365b2365e2c6cbac739c1c074b53a5a8e5a9d2d40ea76167535a6c3ad1b360d366ccd9a186b4b5a4d696a1d8abb1b1c6766c38c35a6b40
  decide +kernel

theorem part_lllllrrrllrllllrlrl : start.l.l.l.l.l.r.r.r.l.l.r.l.l.l.l.r.l.r.l.ok :=
  Work.join start.l.l.l.l.l.r.r.r.l.l.r.l.l.l.l.r.l.r.l (by decide +kernel) part_lllllrrrllrllllrlrll part_lllllrrrllrllllrlrlr

theorem part_lllllrrrllrllllrlrrl : start.l.l.l.l.l.r.r.r.l.l.r.l.l.l.l.r.l.r.r.l.ok := by
  apply Work.checked _ 0x1d3a36399a3ad1cce61b335a6b4361ba3661d4d9a366c6c39a6cc0eb1ccd1b4734d1e339c3b19d30d66b1c6b34e59a366835a746cd98399a6cc6ce35a6b41acd9b00d6c6d19a6cd8cd1ad1ad35a369ad0ccd4d6a6b58666e286d38cd366c668d6b0d9b1cd8669ad8db0ce711b33580e75a473ad8874b55aa35a5ab530355ccd9b0d72361aad66cd86d86c1ad34d37199a9ac35a66a738cd34d6607963728d56ac6ab540
  decide +kernel

theorem part_lllllrrrllrllllrlrrrl : start.l.l.l.l.l.r.r.r.l.l.r.l.l.l.l.r.l.r.r.r.l.ok := by
  apply Work.checked _ 0x7638ced1d84da6b47386cd8c69b5a366c36c7383435a5ab49ad2d690e5729ccb3c66c61ad35a0
  decide +kernel

theorem part_lllllrrrllrllllrlrrrrl : start.l.l.l.l.l.r.r.r.l.l.r.l.l.l.l.r.l.r.r.r.r.l.ok := by
  apply Work.checked _ 0x1d3c8e5a72e4365a9b2d91b2d4d96c83a9cb51ad4d6a0
  decide +kernel

theorem part_lllllrrrllrllllrlrrrrrl : start.l.l.l.l.l.r.r.r.l.l.r.l.l.l.l.r.l.r.r.r.r.r.l.ok := by
  apply Work.checked _ 0x6d2e4d9b168db31726cd8b4365c9b362d1b2e4d9a5a0
  decide +kernel
