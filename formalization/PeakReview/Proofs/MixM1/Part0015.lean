module

public import PeakReview.Proofs.MixM1.Part0014

/-! Mixed root 1, leaves 293806 through 312979 of the proposed subdivision.
The unsigned trace checks both children even if an earlier guard could have closed their parent. -/

@[expose] public section

namespace StatePeaks.Proof.Mesh.Fast.M1

set_option maxHeartbeats 40000000
set_option maxRecDepth 32768

theorem part_llrlrllrllrlllllllrr : start.l.l.r.l.r.l.l.r.l.l.r.l.l.l.l.l.l.l.r.r.ok := by
  apply Work.checked _ 0x79c7389ce3b10f1c9c7363c6c36c6d0dc76361b8db0360f1c72e4e71397273886d3748e7ad070e6d1f60c356c6b2e91b4da1b63996c369ad06d68db00e69cc738e39c709b636d83c78366c731b3639c0c6cd68db1b86d8d86d8dc36c6c1b38d3671cc0ed8db075c03ce4e61ae9c6d878f0475c9ce273939c439e89c6d8d5b0db1b4371b741b636c0ec78072e6724d6ce70d9c18eb4738f1b0d9b0d9e1cc6cf0e60771c3cc03a5ccce9c6c26d5ac4732d4e65b22d56cb5135aa51e9335b1586b4ba71cc6d3c39c136cd399b08d96c9cb916cb64d96c89ab365a8b5ab10db2d927a91b362d6c4e940
  decide +kernel

theorem part_llrlrllrllrlllllllr : start.l.l.r.l.r.l.l.r.l.l.r.l.l.l.l.l.l.l.r.ok :=
  Work.join start.l.l.r.l.r.l.l.r.l.l.r.l.l.l.l.l.l.l.r (by decide +kernel) part_llrlrllrllrlllllllrl part_llrlrllrllrlllllllrr

theorem part_llrlrllrllrlllllll : start.l.l.r.l.r.l.l.r.l.l.r.l.l.l.l.l.l.l.ok :=
  Work.join start.l.l.r.l.r.l.l.r.l.l.r.l.l.l.l.l.l.l (by decide +kernel) part_llrlrllrllrllllllll part_llrlrllrllrlllllllr

theorem part_llrlrllrllrllllllrlll : start.l.l.r.l.r.l.l.r.l.l.r.l.l.l.l.l.l.r.l.l.l.ok := by
  apply Work.checked _ 0x1acd9a2d3a53a56399b1ce36169ad8a6b58b4c36a55a9ad39568aba550
  decide +kernel

theorem part_llrlrllrllrllllllrllrlll : start.l.l.r.l.r.l.l.r.l.l.r.l.l.l.l.l.l.r.l.l.r.l.l.l.ok := by
  apply Work.checked _ 0x6eb9839d4753cd8f083a73a8371cc73985e1b36366c366cd835ac31acd9a2cd99cc6ce398586cd8b6761ae1399b85cce708d9b06cce3b0d9b19acd9a1e0d9a736166cd8d9c366ce0b0d9b1d1b3635a1b8d8b6746b84733603ae61e8794ea3b4d9a36c275b441abca7506d368d9b0da6cda0e8cd669a9acd9a1636669b4d36616754a3566ac5d27529ac366c66ad6866cd8cb1b4d8d98d9b360b3666a6cd9851acd8cd9b13566b45d2366c03a7b1e0763d3b01dc4d6cd367308e73356b106bc70e67c3c0ea79b1e11e4ecd366881d2cd5ad14d8e959a35ac59b34e66c2c6e946b62d6c4cd607b1c3b83ae870eab69a89e91ae930f1c731e38e70766cd1b613ae88ead9a27a40e95999acd5a2b34e95680
  decide +kernel

theorem part_llrlrllrllrllllllrllrllr : start.l.l.r.l.r.l.l.r.l.l.r.l.l.l.l.l.l.r.l.l.r.l.l.r.ok := by
  apply Work.checked _ 0x1bcccd9b0376399ad80f646ecd03c99b1d3d23983d1cecd886d74396e370dc1cb9b61ce1b3c01e8dd99c0da6ccd99b60d99b339b007a3b2764371d9b0ecd807568bb3366c23ad4b5ccc435e91c3a5d9c646d66d1738e4db0872eb48f4ba900db38e67381b7161b66c7435e70874d6e360daeb5036ce399b06da606b36686d9b135ae62366c798e8f31d81b4d8ecc746b66c3ac06b6372399d38365ac72e661ae980f266e3635d30e761b8790f1c73b07474cdc7420da9ad9b11b2f1e8738365b636cd0ec760369b1d8e8f31d06e4da36b1d1b58da806d4eb48d9b1d8ce61b363a99d381bc370e5d30d9d86b86ba403b1c6d696b6263b00
  decide +kernel

theorem part_llrlrllrllrllllllrllrll : start.l.l.r.l.r.l.l.r.l.l.r.l.l.l.l.l.l.r.l.l.r.l.l.ok :=
  Work.join start.l.l.r.l.r.l.l.r.l.l.r.l.l.l.l.l.l.r.l.l.r.l.l (by decide +kernel) part_llrlrllrllrllllllrllrlll part_llrlrllrllrllllllrllrllr

theorem part_llrlrllrllrllllllrllrlrl : start.l.l.r.l.r.l.l.r.l.l.r.l.l.l.l.l.l.r.l.l.r.l.r.l.ok := by
  apply Work.checked _ 0x7ce0f9d03c9d6c78e079c3c71e9d803c9e1bad0f387a763c00eb6271b1b66e138f4986ce365b4d6c26e4367386738cdcc6e6135b880f3b0dc1caecd8d9b0d9b38078e3ad35a0d9b1b16b66c6b601b38e9c73a0d9978cd9c6c6ce36603671cc7a1acda2e71b361cd9b06cd366807670de60fa706ed3a03ce361bb363606aeb35a0e57638d9a6cd0073398e673072ec70e668f38d9b0dc6cd81d9a6cc6cd369a075a6cd0eb680e9ec6e0f83b635687a06aecc76706c0da74599ad62ccc74e8acd69ad166680
  decide +kernel

theorem part_llrlrllrllrllllllrllrlrr : start.l.l.r.l.r.l.l.r.l.l.r.l.l.l.l.l.l.r.l.l.r.l.r.r.ok := by
  apply Work.checked _ 0x1de66a0fc83e7073362ed8d6c0759b344dccdc06b99b13cce988d6b8d9c1e38d9c6cd81ccdc3ce1dc1d01f30dec7036cc9cd73a036ca6b99b11d9c730ecd8d9835b37078e359ac00ece1d3d8c1e4e3b8d8753b36366c01e3b261b362f363613a71ce17669b344366c5d9b1b09ae62eb35a20e569b362eca1b2ba4d9b175a64074f63879b1d81ec70ecd63b00f89e436cd8761cce35d06b668e89ae63730b69c46cd8d9c366b60ea38d9a6b1b366858d9a733459ab58a1ad670cec65a8d9c66b361ace1b4ae706cce6366d0b9c366500
  decide +kernel

theorem part_llrlrllrllrllllllrllrlr : start.l.l.r.l.r.l.l.r.l.l.r.l.l.l.l.l.l.r.l.l.r.l.r.ok :=
  Work.join start.l.l.r.l.r.l.l.r.l.l.r.l.l.l.l.l.l.r.l.l.r.l.r (by decide +kernel) part_llrlrllrllrllllllrllrlrl part_llrlrllrllrllllllrllrlrr

theorem part_llrlrllrllrllllllrllrl : start.l.l.r.l.r.l.l.r.l.l.r.l.l.l.l.l.l.r.l.l.r.l.ok :=
  Work.join start.l.l.r.l.r.l.l.r.l.l.r.l.l.l.l.l.l.r.l.l.r.l (by decide +kernel) part_llrlrllrllrllllllrllrll part_llrlrllrllrllllllrllrlr

theorem part_llrlrllrllrllllllrllrrll : start.l.l.r.l.r.l.l.r.l.l.r.l.l.l.l.l.l.r.l.l.r.r.l.l.ok := by
  apply Work.checked _ 0x1e63d8ee03d8e1db1b9c03ce27336673611e939c6b520df1874f70ec073b6388f326b669cd840d66cd16cd366c26c74ba9346b98ba4d351b34d9b0b59b86cd84d8d6b16cd366c26c371b85ccd9c26b62e91b340ed8db41da781d9a6d60f41ad56b4d138e666a1f18f23d8f07703b358db09d64755b4d44e0752b33359a6cb4d6175269d4ac74ab03d3b075a7360763d06b3b1c639c66e88798f98ee03b1d6d03d27335b311ace7181b333a669ac1e8cd8dc59a3ae87878c6b4cd960ea0
  decide +kernel

theorem part_llrlrllrllrllllllrllrrlr : start.l.l.r.l.r.l.l.r.l.l.r.l.l.l.l.l.l.r.l.l.r.r.l.r.ok := by
  apply Work.checked _ 0x1bab99a0dce370f20dac9b56cc43766c6c1bc6733701bad0dce363a03666cd0e96e91b363a678e0d9b1d33cc740d9b1ae46b8da3c81acd9b19b363a1b362e5cc41cdb362396e361cbc71ce06cd8ec71b8ec0d9b1d8e37347403791b335b0d99cb60d9b1d1b363a01d33792d724c740db3626bb11ba4c6d9b1ae60dd236cd89bd106b586cdc6b8747336709cb9c2f2436b92e930dd266b4da3974c365b1cb661ae98371ae1d1b3356c21ae71ce174cdb1d09ae98ba40d74c0
  decide +kernel

theorem part_llrlrllrllrllllllrllrrl : start.l.l.r.l.r.l.l.r.l.l.r.l.l.l.l.l.l.r.l.l.r.r.l.ok :=
  Work.join start.l.l.r.l.r.l.l.r.l.l.r.l.l.l.l.l.l.r.l.l.r.r.l (by decide +kernel) part_llrlrllrllrllllllrllrrll part_llrlrllrllrllllllrllrrlr

theorem part_llrlrllrllrllllllrllrrrl : start.l.l.r.l.r.l.l.r.l.l.r.l.l.l.l.l.l.r.l.l.r.r.r.l.ok := by
  apply Work.checked _ 0x1ce37588f871cf31835b0e71d33b1d06ccdc6c2f1c6ccd9c6c07a93b1c746e63b835ccc06e358e8e97363639c6ce0e836ccd9a2d99b361078bb1d1e3b039b1b85d9b1b31b36366e00d6ccd9b09ad66b43c71ccd399cc0369b1cce9c1b339a2dc7361b9c1b3366681e9366c6cd8746cd8d9b1b0d6a01ce34e71b036770eb4db037701cec76c7606ec06e4d8da6c36c9b1cd8d81cce70d63ad399ac1e87a30d731ad1d9b31b36703ab66a0eb5a183696669b4da2d4d3a95980
  decide +kernel

theorem part_llrlrllrllrllllllrllrrrrl : start.l.l.r.l.r.l.l.r.l.l.r.l.l.l.l.l.l.r.l.l.r.r.r.r.l.ok := by
  apply Work.checked _ 0x75b1b436cce639b86e361ce700e5ad636c6d81cd8f0d6a3b363670dc6c6cd8039c78e8de06ad39b3636366c6cc06d363ab6683667316ce70ee0d99b33403b38765d88766c78e0d6cd37079b86cd87366c01d9b0db39c6c7603671cdc6c73607333a399b36366366c6cdc00399d385d66b4cd09aeb521d2d31d8e8f1c2eb4e8e98d9b46ce818eb585d9a6cd843973175733426bd480f26b98766cd86e6c0ecd4e6cd03ccd4d9b341dac06f3c3879c703a7c6d1e3c0f339c01ccd98e66ce0cd59b34d44d66b45d2356ccd1674a74a8dc6cd86dc6c1acd61b3635a68e69ccd8361ad8d730b59ad11b36366366c6ce0b355ad34d458d5b3459d280
  decide +kernel

theorem part_llrlrllrllrllllllrllrrrrr : start.l.l.r.l.r.l.l.r.l.l.r.l.l.l.l.l.l.r.l.l.r.r.r.r.r.ok := by
  apply Work.checked _ 0x7c8fb1d80dd9e11f1e0eb63c700ef21e3c9d9b1c80d738f1d09f4475cc4e1ab9d86e13766d08dd38e9c2741b5c363b1c71cd9c373831b8b5a6d8439c6ce1b39c1b366b83ce1d86b35839c71b98f3080
  decide +kernel

theorem part_llrlrllrllrllllllrllrrrr : start.l.l.r.l.r.l.l.r.l.l.r.l.l.l.l.l.l.r.l.l.r.r.r.r.ok :=
  Work.join start.l.l.r.l.r.l.l.r.l.l.r.l.l.l.l.l.l.r.l.l.r.r.r.r (by decide +kernel) part_llrlrllrllrllllllrllrrrrl part_llrlrllrllrllllllrllrrrrr

theorem part_llrlrllrllrllllllrllrrr : start.l.l.r.l.r.l.l.r.l.l.r.l.l.l.l.l.l.r.l.l.r.r.r.ok :=
  Work.join start.l.l.r.l.r.l.l.r.l.l.r.l.l.l.l.l.l.r.l.l.r.r.r (by decide +kernel) part_llrlrllrllrllllllrllrrrl part_llrlrllrllrllllllrllrrrr

theorem part_llrlrllrllrllllllrllrr : start.l.l.r.l.r.l.l.r.l.l.r.l.l.l.l.l.l.r.l.l.r.r.ok :=
  Work.join start.l.l.r.l.r.l.l.r.l.l.r.l.l.l.l.l.l.r.l.l.r.r (by decide +kernel) part_llrlrllrllrllllllrllrrl part_llrlrllrllrllllllrllrrr

theorem part_llrlrllrllrllllllrllr : start.l.l.r.l.r.l.l.r.l.l.r.l.l.l.l.l.l.r.l.l.r.ok :=
  Work.join start.l.l.r.l.r.l.l.r.l.l.r.l.l.l.l.l.l.r.l.l.r (by decide +kernel) part_llrlrllrllrllllllrllrl part_llrlrllrllrllllllrllrr

theorem part_llrlrllrllrllllllrll : start.l.l.r.l.r.l.l.r.l.l.r.l.l.l.l.l.l.r.l.l.ok :=
  Work.join start.l.l.r.l.r.l.l.r.l.l.r.l.l.l.l.l.l.r.l.l (by decide +kernel) part_llrlrllrllrllllllrlll part_llrlrllrllrllllllrllr

theorem part_llrlrllrllrllllllrlr : start.l.l.r.l.r.l.l.r.l.l.r.l.l.l.l.l.l.r.l.r.ok := by
  apply Work.checked _ 0x1e4f38dc6e0e71bce0dc039ae66e38738dc700f38e6c39c78d81cf43c6e0f1e3c0eb6271cc6d9b13b48f4986cd8d9b0e6c733601d9cc7339c0f7071b8db07cc3c371b606b3668d99a9b336600dce3ce3b0dd80e71e6746ec01cd73371c399b8e01e71e3878f1c0f8f07c1b66c4eb623ad89c37326d9b11b664eb4839c738d874ec3cc761cc03cce70e66ce073c3c6e0f1e3703669e4cd86ccdb263666cd800dacd9a27a474e8b64d1d6933a561d2e66c74e36136b36623b1e6174e89cb0dacd9a27a46b35a2ea4c0
  decide +kernel

theorem part_llrlrllrllrllllllrl : start.l.l.r.l.r.l.l.r.l.l.r.l.l.l.l.l.l.r.l.ok :=
  Work.join start.l.l.r.l.r.l.l.r.l.l.r.l.l.l.l.l.l.r.l (by decide +kernel) part_llrlrllrllrllllllrll part_llrlrllrllrllllllrlr

theorem part_llrlrllrllrllllllrrlll : start.l.l.r.l.r.l.l.r.l.l.r.l.l.l.l.l.l.r.r.l.l.l.ok := by
  apply Work.checked _ 0x6acd96a36c785b4f09b368b690f19ab1b2d4e7173882d9b1b8b346cd8d59b2c13599a9b2cce5985ab5a23666cd17525a9d2a9b4e2b665356b15d28d6c5c9916ad59a626ad58a3b1c6c738d5a873399cc1b61b34d9b0d6cd826accdc5b268d99ab53960baa7511aad36656b28d65a9acb9135a6ab46d4da22d69aac6a9ad35a3669139599a9b2b534d516ad5a20
  decide +kernel

theorem part_llrlrllrllrllllllrrllrl : start.l.l.r.l.r.l.l.r.l.l.r.l.l.l.l.l.l.r.r.l.l.r.l.ok := by
  apply Work.checked _ 0x1ae3743a5d9c64356c6bb3620e71b3741b8d70359ad0e66b66c3539c6c5b3621b3971ca6cd8b66c41cd6639cb304eb45e66c6ce3984796ad6886bacd9a23874bb38d88eb58b99a6cd10d76691dad6205b363ab4d85a6a7a2d31ad3535a6a08d69aeb21b4f06e35d0da6e05b355a6b62e43ab0e6d536a1b69b027a38e635d6471ce0ba6aad59a10
  decide +kernel

theorem part_llrlrllrllrllllllrrllrr : start.l.l.r.l.r.l.l.r.l.l.r.l.l.l.l.l.l.r.r.l.l.r.r.ok := by
  apply Work.checked _ 0x1d38e62ece8e6366c18f45d9a733610d6c5d99d3609aeb588366c5e718e1d5a2ece398d9cc21b34bb3135d9a733440e8d9ad9ac3b30ec760b5a99b4c4e99d63a16b59886e99d31749d28733b1d1b1ad1b33626d98ea3b1c2d6a6b1ad10d9ccd8b66c4e99cc5d204d75ac471ce1cbad399a23e437a4705ad8d599d6a2d3535608de89c6c6cbac4de90e9c174cdad2d3a51c26cce668b90
  decide +kernel

theorem part_llrlrllrllrllllllrrllr : start.l.l.r.l.r.l.l.r.l.l.r.l.l.l.l.l.l.r.r.l.l.r.ok :=
  Work.join start.l.l.r.l.r.l.l.r.l.l.r.l.l.l.l.l.l.r.r.l.l.r (by decide +kernel) part_llrlrllrllrllllllrrllrl part_llrlrllrllrllllllrrllrr

theorem part_llrlrllrllrllllllrrll : start.l.l.r.l.r.l.l.r.l.l.r.l.l.l.l.l.l.r.r.l.l.ok :=
  Work.join start.l.l.r.l.r.l.l.r.l.l.r.l.l.l.l.l.l.r.r.l.l (by decide +kernel) part_llrlrllrllrllllllrrlll part_llrlrllrllrllllllrrllr

theorem part_llrlrllrllrllllllrrlrl : start.l.l.r.l.r.l.l.r.l.l.r.l.l.l.l.l.l.r.r.l.r.l.ok := by
  apply Work.checked _ 0x1e63f0bce10f663bc43e61d8ee63c0374d9741d9c3d33983b34e1d9b1a6cd00f387e21ba3b3876670072e9c72d9b0dd90738d97474eb01b8db076671b36c36703ace35ad1b03b38b476696872d9d1cc6cd86d63a0e5b33535a39c03c99e65c8ea00f8e70cf3861e6738783ce3a5a3b01add1b66c46cdb3621ba36b03666e8dd683a6ce35ac3671d40d9e1b66c5ad20e673b31d981cf0e6b358035d993b38c8e66ad89ce399a6d39843b361d9b066cd8d66cd0d9b1ab5a0d0ed91db321d3a2ed361da6c181aecd3276473356b344e674875a38b66c746b491db323b50e9c5d68e200
  decide +kernel

theorem part_llrlrllrllrllllllrrlrrll : start.l.l.r.l.r.l.l.r.l.l.r.l.l.l.l.l.l.r.r.l.r.r.l.l.ok := by
  apply Work.checked _ 0x6bb32767191cce669ce13671b368d8d9ad08766c3b360d9b1ad86cd8d683876cc8ed9b190e9d1766c3b360c0d7564e8e71aad989ccc3b19b362d918ed66476874cbac640de4f30f3879c07a7906ce356b1371a6c6ada6688e66c66cd8d4e71c8d0d9b1e46cd89b362d6b11b4399b34e689ccd9d1cc6cd8d98473b0e93669b61ab66886cd8d9a6cd8366c6ad9a0cd9b1b361ad46d36369b09a06f27479c3b03d30da6a6c66ce26b3369a8ba46ad8acc73355b34d44e672366a761d26cec2366c5b25aada68ba480
  decide +kernel

theorem part_llrlrllrllrllllllrrlrrlr : start.l.l.r.l.r.l.l.r.l.l.r.l.l.l.l.l.l.r.r.l.r.r.l.r.ok := by
  apply Work.checked _ 0x1dcd6473686e8d839cc5d68dc3a6765c0d5a6ba0dc737606e36700dd9c6cd81ceb1ccd9b01ecc3766c06ad9b136ba623d2636ce31acb99cc46d693ad206d6e0d6ce366c1ad9c6b8d80db4766c3666cd83b361b335b00f4764ec86cece1d9c035cce62e673135d317921e974986cd9c746ce3a1e38f1c2e99d310dad2d6935a5d200
  decide +kernel

theorem part_llrlrllrllrllllllrrlrrl : start.l.l.r.l.r.l.l.r.l.l.r.l.l.l.l.l.l.r.r.l.r.r.l.ok :=
  Work.join start.l.l.r.l.r.l.l.r.l.l.r.l.l.l.l.l.l.r.r.l.r.r.l (by decide +kernel) part_llrlrllrllrllllllrrlrrll part_llrlrllrllrllllllrrlrrlr

theorem part_llrlrllrllrllllllrrlrrrll : start.l.l.r.l.r.l.l.r.l.l.r.l.l.l.l.l.l.r.r.l.r.r.r.l.l.ok := by
  apply Work.checked _ 0x7670f32f10ec766c1d9c3b34e03c7a3a740dc6c6b986b66c760eb66079c3b0ec7682e9b4d68da639c6d1b35a07a06cd362ecd84e5d8e175733421ad9b0de66c0e786c6b61ae71b86cd83acd680d97474eb0738e62db36366c1c072da7386cd9a1b4d8e66b603a5ad34d68d69ad1b353603ce1e1b34da366c6b506d9b0ec356b3036726e3474ccd69b46c35c1b35366a3aa706cd8d939c7387388ea70d669a9ccd8d6443b3639b0dc68769b46cc6cd41cb66c6b661b36369b03a5acd35a3669acd01cb66b46cc6cd878e0e5b3534d9a39839c6b91cd1d334da66c36741ce356a366a3aa9c00
  decide +kernel

theorem part_llrlrllrllrllllllrrlrrrlr : start.l.l.r.l.r.l.l.r.l.l.r.l.l.l.l.l.l.r.r.l.r.r.r.l.r.ok := by
  apply Work.checked _ 0x1f99b380fc83e61ce363a3ccd9c366ce01e38f3a0e66c738e6175cc6b9806d9b1b1d0d71763a3c7608ece339c61ad9b1a9b363641d99b30ec71accd99a01d99b0d6cce6e361d80fa70738d8bae6367300dcb5b06adc6c479c69cc3b3639936683ccce661ad9a6a6cd8d400
  decide +kernel

theorem part_llrlrllrllrllllllrrlrrrl : start.l.l.r.l.r.l.l.r.l.l.r.l.l.l.l.l.l.r.r.l.r.r.r.l.ok :=
  Work.join start.l.l.r.l.r.l.l.r.l.l.r.l.l.l.l.l.l.r.r.l.r.r.r.l (by decide +kernel) part_llrlrllrllrllllllrrlrrrll part_llrlrllrllrllllllrrlrrrlr

theorem part_llrlrllrllrllllllrrlrrrr : start.l.l.r.l.r.l.l.r.l.l.r.l.l.l.l.l.l.r.r.l.r.r.r.r.ok := by
  apply Work.checked _ 0x7c9d687666c35b34db8dc1dc01cece1cb99b03ce1e66c1e670ece70e4dc680798eb437661e63ccc039764e35ccd86eccd980e786cb5a3780ec9e8758f40f38cce71b2738e41e6667335399a81f14ea396cd68d98d9b0d1cb599b3107b13d88f629e500
  decide +kernel

theorem part_llrlrllrllrllllllrrlrrr : start.l.l.r.l.r.l.l.r.l.l.r.l.l.l.l.l.l.r.r.l.r.r.r.ok :=
  Work.join start.l.l.r.l.r.l.l.r.l.l.r.l.l.l.l.l.l.r.r.l.r.r.r (by decide +kernel) part_llrlrllrllrllllllrrlrrrl part_llrlrllrllrllllllrrlrrrr

theorem part_llrlrllrllrllllllrrlrr : start.l.l.r.l.r.l.l.r.l.l.r.l.l.l.l.l.l.r.r.l.r.r.ok :=
  Work.join start.l.l.r.l.r.l.l.r.l.l.r.l.l.l.l.l.l.r.r.l.r.r (by decide +kernel) part_llrlrllrllrllllllrrlrrl part_llrlrllrllrllllllrrlrrr

theorem part_llrlrllrllrllllllrrlr : start.l.l.r.l.r.l.l.r.l.l.r.l.l.l.l.l.l.r.r.l.r.ok :=
  Work.join start.l.l.r.l.r.l.l.r.l.l.r.l.l.l.l.l.l.r.r.l.r (by decide +kernel) part_llrlrllrllrllllllrrlrl part_llrlrllrllrllllllrrlrr

theorem part_llrlrllrllrllllllrrl : start.l.l.r.l.r.l.l.r.l.l.r.l.l.l.l.l.l.r.r.l.ok :=
  Work.join start.l.l.r.l.r.l.l.r.l.l.r.l.l.l.l.l.l.r.r.l (by decide +kernel) part_llrlrllrllrllllllrrll part_llrlrllrllrllllllrrlr

theorem part_llrlrllrllrllllllrrrl : start.l.l.r.l.r.l.l.r.l.l.r.l.l.l.l.l.l.r.r.r.l.ok := by
  apply Work.checked _ 0x1cd8dc6c39c6e360e4d5b1cbb11ad8bb135d6c21b7a0d974c3665b1ad2ece106b5878e2359b345b938e9c37626e1d382763cc2e9d10d66cd16bae13c3a70d65d89bad486e4e09d2e66c738e611b366c366cd82d9b31b366c1359a6cd616ad6883c71b8dc1e3c6e06b58e1e35d0db8356c6ccba60e71cd741b8d5b03669ccd0e646cd399b0b5d89b86eb44f06b6374365d89bd20743cc761753b087336398b5b1b2eb21b4dd06e35d0d9b81d0d66cc5bd238e70d7591e1e38239b61b61736c36c26cd98d9b342d9a6cd9840
  decide +kernel

theorem part_llrlrllrllrllllllrrrr : start.l.l.r.l.r.l.l.r.l.l.r.l.l.l.l.l.l.r.r.r.r.ok := by
  apply Work.checked _ 0x1e7ce1c1f9c037b0f0f335a4e71e6039e1d6c9ce3a00f9e0f06b9d473b461eb0db35a0d9b0739d30f5a1b01f1e3c1e3c780fa3c1f41cdd83cc9bd380db3626d6c4763b0ec780e6e86d9379c06e64db3623a74763b000f8f9c1d983e0793b8f46383e783dc06b9cc737606e8db388d9d3a07636c36b473800
  decide +kernel

theorem part_llrlrllrllrllllllrrr : start.l.l.r.l.r.l.l.r.l.l.r.l.l.l.l.l.l.r.r.r.ok :=
  Work.join start.l.l.r.l.r.l.l.r.l.l.r.l.l.l.l.l.l.r.r.r (by decide +kernel) part_llrlrllrllrllllllrrrl part_llrlrllrllrllllllrrrr

theorem part_llrlrllrllrllllllrr : start.l.l.r.l.r.l.l.r.l.l.r.l.l.l.l.l.l.r.r.ok :=
  Work.join start.l.l.r.l.r.l.l.r.l.l.r.l.l.l.l.l.l.r.r (by decide +kernel) part_llrlrllrllrllllllrrl part_llrlrllrllrllllllrrr

theorem part_llrlrllrllrllllllr : start.l.l.r.l.r.l.l.r.l.l.r.l.l.l.l.l.l.r.ok :=
  Work.join start.l.l.r.l.r.l.l.r.l.l.r.l.l.l.l.l.l.r (by decide +kernel) part_llrlrllrllrllllllrl part_llrlrllrllrllllllrr

theorem part_llrlrllrllrllllll : start.l.l.r.l.r.l.l.r.l.l.r.l.l.l.l.l.l.ok :=
  Work.join start.l.l.r.l.r.l.l.r.l.l.r.l.l.l.l.l.l (by decide +kernel) part_llrlrllrllrlllllll part_llrlrllrllrllllllr

theorem part_llrlrllrllrlllllrll : start.l.l.r.l.r.l.l.r.l.l.r.l.l.l.l.l.r.l.l.ok := by
  apply Work.checked _ 0x1b8e70f1e383a4da66c6d368e619ce236ad989d3b0b6436b5271b34d9b0ba4d6a50e78f06e781ab6689b6368da7436c6d86d368356cc367541acb699b1b4dc398743c71ab5874ec21d2d9a6d38d84d6ad988d9b1cd87546d36c26cd366c2e90356ac356cc5a74a6c6d33635b17589d2f4874c33a6abd15a984d99ce345a3a969a1aad668ad34d9a6ab1d33635a6a19ad589ab59a29d54aa18
  decide +kernel

theorem part_llrlrllrllrlllllrlrll : start.l.l.r.l.r.l.l.r.l.l.r.l.l.l.l.l.r.l.r.l.l.ok := by
  apply Work.checked _ 0x752
  decide +kernel

theorem part_llrlrllrllrlllllrlrlrl : start.l.l.r.l.r.l.l.r.l.l.r.l.l.l.l.l.r.l.r.l.r.l.ok := by
  apply Work.checked _ 0x1b36399b0d6c7339835caa8d69a9b35a13669a9b3636685d523596cd3515a752a369b3986d9b06cb54d4d69ad1b2b521cd9b0ecd836aa1b36399b0da6ce60d5aacc366a6cd9a11ccd8d9a36731b360ba4d56cd3514d65b34d4574a0
  decide +kernel

theorem part_llrlrllrllrlllllrlrlrr : start.l.l.r.l.r.l.l.r.l.l.r.l.l.l.l.l.r.l.r.l.r.r.ok := by
  apply Work.checked _ 0x1b635c5d2369d0ec6c733361b4da0d6c8d6cd8ba4d6947a546cd9b1ad1b3626cd8b5a436b4b93a50743a5e91c6c6cd8bb88d7a43661d1d356acc2365d3345ae926b64b43b1b1d68dd606d8db075a39bb0371b6074cd35a74b46c1ce8d6cd86b86cd8d68d9b10d9ace34d69720d9cb671b360e5b3a07359b3a1b20e5e95306cd8e8db3a0d769b8435a5d1af48399b361bb2d906e3738d6a06b33a35d69035738d0d974cd1ad4d4d537869ab946b4d41874da3639b47383a3ac66d9a3a84e669b8d8d85eaa20
  decide +kernel

theorem part_llrlrllrllrlllllrlrlr : start.l.l.r.l.r.l.l.r.l.l.r.l.l.l.l.l.r.l.r.l.r.ok :=
  Work.join start.l.l.r.l.r.l.l.r.l.l.r.l.l.l.l.l.r.l.r.l.r (by decide +kernel) part_llrlrllrllrlllllrlrlrl part_llrlrllrllrlllllrlrlrr

theorem part_llrlrllrllrlllllrlrl : start.l.l.r.l.r.l.l.r.l.l.r.l.l.l.l.l.r.l.r.l.ok :=
  Work.join start.l.l.r.l.r.l.l.r.l.l.r.l.l.l.l.l.r.l.r.l (by decide +kernel) part_llrlrllrllrlllllrlrll part_llrlrllrllrlllllrlrlr

theorem part_llrlrllrllrlllllrlrr : start.l.l.r.l.r.l.l.r.l.l.r.l.l.l.l.l.r.l.r.r.ok := by
  apply Work.checked _ 0x770f0e5a6c9b4e4e64369cd1ce31b4da39c61ccd369b46c39c0dcf079c1ab99a26d8da369c36c6d86d368356cc3d039c6e2738dc46ad989b4da3a636c6d874da0d6a31ad2e669b4e361399d46a0e673939c4e72738878da39e18f1b4788da6cb46d3873636c369b41ce079c3b83996c9ccb990f1b61b636c1e36c36c6d81b4cd365a6e1cc1da9b5a01ce3939c7239c6738e136c6d874da1b636c39b607334d9b1b0636746d8dc369c36c6e1b4d835b21ad96cd0e03674a9a6ea4e355b2d45d268d9a0
  decide +kernel

theorem part_llrlrllrllrlllllrlr : start.l.l.r.l.r.l.l.r.l.l.r.l.l.l.l.l.r.l.r.ok :=
  Work.join start.l.l.r.l.r.l.l.r.l.l.r.l.l.l.l.l.r.l.r (by decide +kernel) part_llrlrllrllrlllllrlrl part_llrlrllrllrlllllrlrr

theorem part_llrlrllrllrlllllrl : start.l.l.r.l.r.l.l.r.l.l.r.l.l.l.l.l.r.l.ok :=
  Work.join start.l.l.r.l.r.l.l.r.l.l.r.l.l.l.l.l.r.l (by decide +kernel) part_llrlrllrllrlllllrll part_llrlrllrllrlllllrlr

theorem part_llrlrllrllrlllllrrlll : start.l.l.r.l.r.l.l.r.l.l.r.l.l.l.l.l.r.r.l.l.l.ok := by
  apply Work.checked _ 0x1ab5a5a668ea8
  decide +kernel

theorem part_llrlrllrllrlllllrrllrll : start.l.l.r.l.r.l.l.r.l.l.r.l.l.l.l.l.r.r.l.l.r.l.l.ok := by
  apply Work.checked _ 0x6d6c4dd2363738e86d9b11b5c93d20e8d6cd8b99b84d69748774986cd9b1d1ae363c86cd8b66b8436b62e5cc4e97481ae43669b5b13a3617538dae62d724e947423ce1d66cc1dc3d073339c639c66b887b1e0ed8db03d3b075a73603c9ce3a91cb39e181b333a975269b1ab07a8cd8dc59a8ecd36c1e87a8c7333537160ea1b36365c9a3b1e86c738cdd1365a0ea355b34d510
  decide +kernel
