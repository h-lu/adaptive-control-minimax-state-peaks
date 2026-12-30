module

public import PeakReview.Proofs.MixM2.Part0000

/-! Mixed root 2, leaves 17534 through 34958 of the proposed subdivision.
The unsigned trace checks both children even if an earlier guard could have closed their parent. -/

@[expose] public section

namespace StatePeaks.Proof.Mesh.Fast.M2

set_option maxHeartbeats 40000000
set_option maxRecDepth 32768

theorem part_lllllllllrrlllrrlrrllrlr : start.l.l.l.l.l.l.l.l.l.r.r.l.l.l.r.r.l.r.r.l.l.r.l.r.ok := by
  apply Work.checked _ 0x1b638e738d9c1b5a0d6cd8d6c0e5b5a3b075a70396b3598d6876706d69c3a0d669b1b36358d5a8d5a6a1b5986ccd5a6c6c3a86ccd669a3a35b31837638791e4e1e4e361b2d9b1b0db34d83b276436a71b036c719b366c39cce70371e0738b9b46da1ce0735cc36c39c35a6ac6cd586d8db036c71c9b34da36701ad371a3671acd0d9b43669ad1b1b6366835ac733586e1b334d9b0359a6ac6b31ad8d9b06cb66686b34d366b0d5b301cadb47872378e30e719b4ce706adc839ce346d878e1ce34d698d9b0d9ccd98739681b638e4d9b1b1cd9a36c06b4b6c70d696b358d683726d6900
  decide +kernel

theorem part_lllllllllrrlllrrlrrllrl : start.l.l.l.l.l.l.l.l.l.r.r.l.l.l.r.r.l.r.r.l.l.r.l.ok :=
  Work.join start.l.l.l.l.l.l.l.l.l.r.r.l.l.l.r.r.l.r.r.l.l.r.l (by decide +kernel) part_lllllllllrrlllrrlrrllrll part_lllllllllrrlllrrlrrllrlr

theorem part_lllllllllrrlllrrlrrllrrl : start.l.l.l.l.l.l.l.l.l.r.r.l.l.l.r.r.l.r.r.l.l.r.r.l.ok := by
  apply Work.checked _ 0x1d2e63ac5e30d69cb436b1758c72e4399c9b1c6b98ec36d06b4d8d698d9b360da366b346d9b41ad366d3806d2dc635a6ce4674dc8e06d38d369c68e8e5a6a6b46b31b3670d6b0d69c1ba6435696ccb94c0
  decide +kernel

theorem part_lllllllllrrlllrrlrrllrrrl : start.l.l.l.l.l.l.l.l.l.r.r.l.l.l.r.r.l.r.r.l.l.r.r.r.l.ok := by
  apply Work.checked _ 0x1ce2dce1b9b818db8785b6366c36738e6c0e703c716b368c6dc6e0db833671b4c6cd6c707380d9b61b8da1c6d38cd86cd8dc738369b1ab358370d66c6ad1ad31b8e701b4e34d335c6ce1b51ad386e39874ae5035dc3c31ce2db39c1b6868732d963b1c5ad368e41cdc70dcc3371c74c73391b98e0db1d38d9b06ce6687386d36366c366726b439c66ccc366e361b71c03566c6b4d68e9c35a6b1cb4d00
  decide +kernel

theorem part_lllllllllrrlllrrlrrllrrrr : start.l.l.l.l.l.l.l.l.l.r.r.l.l.l.r.r.l.r.r.l.l.r.r.r.r.ok := by
  apply Work.checked _ 0x1b335a6d0d9acc371cd8e6c1cdc6d80dc733a4e5b4c0d9ab1ad86d8d9c6cd8367336701b3669acc6cd6680da71b336c6397486d86d38d9a9b8d8d61acd660dad3680e5c9cb46b35872e4d686b3639672e70359acb60d5ace31b41ad7271872cd4d58d66359b86b361accd8e5b07333963568372d35341b4e34da9c68e8d9a69d2cd4d63561d40d6c6d1b71b836e06b5c9b41ccdad1b60dad8e81ad69c38dad8d87906b3356366c366c746b9c386e3398369c6b938da6399a0d9a6c6ccd3666366c1cb599ab1b340d669ac9b1ab5a6c36b480
  decide +kernel

theorem part_lllllllllrrlllrrlrrllrrr : start.l.l.l.l.l.l.l.l.l.r.r.l.l.l.r.r.l.r.r.l.l.r.r.r.ok :=
  Work.join start.l.l.l.l.l.l.l.l.l.r.r.l.l.l.r.r.l.r.r.l.l.r.r.r (by decide +kernel) part_lllllllllrrlllrrlrrllrrrl part_lllllllllrrlllrrlrrllrrrr

theorem part_lllllllllrrlllrrlrrllrr : start.l.l.l.l.l.l.l.l.l.r.r.l.l.l.r.r.l.r.r.l.l.r.r.ok :=
  Work.join start.l.l.l.l.l.l.l.l.l.r.r.l.l.l.r.r.l.r.r.l.l.r.r (by decide +kernel) part_lllllllllrrlllrrlrrllrrl part_lllllllllrrlllrrlrrllrrr

theorem part_lllllllllrrlllrrlrrllr : start.l.l.l.l.l.l.l.l.l.r.r.l.l.l.r.r.l.r.r.l.l.r.ok :=
  Work.join start.l.l.l.l.l.l.l.l.l.r.r.l.l.l.r.r.l.r.r.l.l.r (by decide +kernel) part_lllllllllrrlllrrlrrllrl part_lllllllllrrlllrrlrrllrr

theorem part_lllllllllrrlllrrlrrll : start.l.l.l.l.l.l.l.l.l.r.r.l.l.l.r.r.l.r.r.l.l.ok :=
  Work.join start.l.l.l.l.l.l.l.l.l.r.r.l.l.l.r.r.l.r.r.l.l (by decide +kernel) part_lllllllllrrlllrrlrrlll part_lllllllllrrlllrrlrrllr

theorem part_lllllllllrrlllrrlrrlr : start.l.l.l.l.l.l.l.l.l.r.r.l.l.l.r.r.l.r.r.l.r.ok := by
  apply Work.checked _ 0x6cd8d9b0e719ae61cce4de381ae638d78e1e980d9c6cd87333636743671d380d9b1b4d6a35a6b990738e7473680d9b1ad1ccf318d721ad33972741b8dc359ce3361acd99c0d9c6b3568d9ac0399b31acf2370f31c7306b4d9a6cc1b398dac6c6ae58da0d69b38d9c06ace5a6a35b0d9c6cc7339370d670e5c9c6ce06b4d71b1b8d00d6c6733a63686b4cd73186cd8d69cad1b60e66cd6381ad3a396b9386b6906ace669a35ac365a72b9635a35c686ad99a0d69c6ace99a6a35ab00
  decide +kernel

theorem part_lllllllllrrlllrrlrrl : start.l.l.l.l.l.l.l.l.l.r.r.l.l.l.r.r.l.r.r.l.ok :=
  Work.join start.l.l.l.l.l.l.l.l.l.r.r.l.l.l.r.r.l.r.r.l (by decide +kernel) part_lllllllllrrlllrrlrrll part_lllllllllrrlllrrlrrlr

theorem part_lllllllllrrlllrrlrrrl : start.l.l.l.l.l.l.l.l.l.r.r.l.l.l.r.r.l.r.r.r.l.ok := by
  apply Work.checked _ 0x1b4da35a70e6c6cda0da8d9a9ab1b358d99b3606d643966ce8e919b34d9a6ad46b4d60e82e5a7370b6586cb539c73619ccb04b59b1ad8d9ac1d46b366b60e86b366b46b4c38db3361c17363365a3719ac369ad86c6cb46cd8e356093696b699a31b45aad99a6636896d633a4d62d9a69b1ad1b3363a1ab4ba448
  decide +kernel

theorem part_lllllllllrrlllrrlrrrr : start.l.l.l.l.l.l.l.l.l.r.r.l.l.l.r.r.l.r.r.r.r.ok := by
  apply Work.checked _ 0x1b358d66ccc365b26cb5a4366d1acd6c1dc3c398d70ec7878e1adb0399ce1c6d3636d8760db40369b61b535a86e36c369ab91ad39c5cc035cc6b91ae4e86d8da35a9ad40d9b1accd61b2d935a5b21b36366c3c71ce1b873393c1cbb1e0ec378e1c06cd8d9b0d5a9ab50d9c6cd872b98d6c3c719b3872b9806b4d4d668d9b1b346cb5365c80d5ad31ae46b693686cd9c368da66b69d0e1ae41ad8db0d6a6d0db1b61ab4e716c35ab01cb4da66d306d3393968e9726b0d9a6a6da70e3c98e5a0d66c6b346ab5355a86cd8d98db1e19b4e1ce3361b4e336396700d69acd3969b00
  decide +kernel

theorem part_lllllllllrrlllrrlrrr : start.l.l.l.l.l.l.l.l.l.r.r.l.l.l.r.r.l.r.r.r.ok :=
  Work.join start.l.l.l.l.l.l.l.l.l.r.r.l.l.l.r.r.l.r.r.r (by decide +kernel) part_lllllllllrrlllrrlrrrl part_lllllllllrrlllrrlrrrr

theorem part_lllllllllrrlllrrlrr : start.l.l.l.l.l.l.l.l.l.r.r.l.l.l.r.r.l.r.r.ok :=
  Work.join start.l.l.l.l.l.l.l.l.l.r.r.l.l.l.r.r.l.r.r (by decide +kernel) part_lllllllllrrlllrrlrrl part_lllllllllrrlllrrlrrr

theorem part_lllllllllrrlllrrlr : start.l.l.l.l.l.l.l.l.l.r.r.l.l.l.r.r.l.r.ok :=
  Work.join start.l.l.l.l.l.l.l.l.l.r.r.l.l.l.r.r.l.r (by decide +kernel) part_lllllllllrrlllrrlrl part_lllllllllrrlllrrlrr

theorem part_lllllllllrrlllrrl : start.l.l.l.l.l.l.l.l.l.r.r.l.l.l.r.r.l.ok :=
  Work.join start.l.l.l.l.l.l.l.l.l.r.r.l.l.l.r.r.l (by decide +kernel) part_lllllllllrrlllrrll part_lllllllllrrlllrrlr

theorem part_lllllllllrrlllrrr : start.l.l.l.l.l.l.l.l.l.r.r.l.l.l.r.r.r.ok := by
  apply Work.checked _ 0x6ce7474e873b0db3386d981ce70e73c074ce4d9cc0d674ce63a66d38399a6ce60d8356d9b18db48bc7449ada717290e71ce1cec36ae1b660e746d6373039e3c1b9e03a66b4e1b35a61b36c7435d8e806b3a66d386b6986b93721cce9c06e3738370d69a366d368dce1b7036e06cd6c706aeb46c74c758e3a46d435cae5306ce71d8e1b60d9b383669cb4d68e5a6b0d9acd06cd9b01b5b88dad0db2c6d0db9c47586d96c36c06b4d68db0d726d0d9ab586d61b55380d9b4669b638da70db1c6d38397272e4399cc72d00e5c9ad1cad1b5ce23a74369b70ec2e669c91d3a80daa6cdc365a72d06b586b693686b74534f2a90
  decide +kernel

theorem part_lllllllllrrlllrr : start.l.l.l.l.l.l.l.l.l.r.r.l.l.l.r.r.ok :=
  Work.join start.l.l.l.l.l.l.l.l.l.r.r.l.l.l.r.r (by decide +kernel) part_lllllllllrrlllrrl part_lllllllllrrlllrrr

theorem part_lllllllllrrlllr : start.l.l.l.l.l.l.l.l.l.r.r.l.l.l.r.ok :=
  Work.join start.l.l.l.l.l.l.l.l.l.r.r.l.l.l.r (by decide +kernel) part_lllllllllrrlllrl part_lllllllllrrlllrr

theorem part_lllllllllrrlll : start.l.l.l.l.l.l.l.l.l.r.r.l.l.l.ok :=
  Work.join start.l.l.l.l.l.l.l.l.l.r.r.l.l.l (by decide +kernel) part_lllllllllrrllll part_lllllllllrrlllr

theorem part_lllllllllrrllrll : start.l.l.l.l.l.l.l.l.l.r.r.l.l.r.l.l.ok := by
  apply Work.checked _ 0x1b3635c6e1b4e86cc39c6c6e334366c6b935b1ad835b1b81b4d8da6c6c0d9b1b38e634733636661b3635a6b636c1b3398359b1ace636039c669b331acd1ad366c3a6d0d98d69b46d3a1ac36666cc1ccccd98d668d6c6b61b4e86cc6d3a3a4d1ce334d603b1b1a9b394d47636364db1ac6a1ccd3669a399a6cd340d665a9ae638b51aad996a1b32cda71d386c69a8d56b32c1ad3635aa740
  decide +kernel

theorem part_lllllllllrrllrlrl : start.l.l.l.l.l.l.l.l.l.r.r.l.l.r.l.r.l.ok := by
  apply Work.checked _ 0x1d3365a3b8731d1b3670d36436b46b36968399b358da1e47931cb69c38e61b35a36c359a7334d61acd66c0e66d63a0d6cd68ec1e435ac6d86b359a35ad072e986b69c381d334e64e66d6386d1ad1cba638d036a6b51ba1ce8cd93a71a73343969b2d40
  decide +kernel

theorem part_lllllllllrrllrlrrl : start.l.l.l.l.l.l.l.l.l.r.r.l.l.r.l.r.r.l.ok := by
  apply Work.checked _ 0x79c731b360db660ecd36686da0ecd1b38753669c0ecd8d9b06e1d9a6cd0d8766c730d9c3ad61ab039b34d9a3669b343666cc6ccd981cd5a9b1ab535a06d9b1b0db06cd9a69ac6cd34d98366b3666836ad1b606d9a6cd1acd61acd635a836b660db331b0d9b3366359ac3666cc6ad60735ad381b66c3680
  decide +kernel

theorem part_lllllllllrrllrlrrr : start.l.l.l.l.l.l.l.l.l.r.r.l.l.r.l.r.r.r.ok := by
  apply Work.checked _ 0x1d99b0e6b35b1b60d9a0eb3587366c6ce1b38e700eb61cd9cc6c1d9b0e738d8e71b00d9ce1cd8db0d9d387360d9b4e06ce70d8d6c6d1ad3686c1bc37836d1b839c7386cdc1b98d68d74c6b90da6b46b98d681ad8db0d6ce1ad6039c7386ce70d9ce0738e9c1b34d9b0d66cd83666b4d86ccd66c0e9d1d3806ce6399b6386d0d9a6c7339360de1e1b8dc1b36370e69b4d686cd9a0e66d381cd8dc39ce1b98399cc366b46d86b668dac1ccd00
  decide +kernel

theorem part_lllllllllrrllrlrr : start.l.l.l.l.l.l.l.l.l.r.r.l.l.r.l.r.r.ok :=
  Work.join start.l.l.l.l.l.l.l.l.l.r.r.l.l.r.l.r.r (by decide +kernel) part_lllllllllrrllrlrrl part_lllllllllrrllrlrrr

theorem part_lllllllllrrllrlr : start.l.l.l.l.l.l.l.l.l.r.r.l.l.r.l.r.ok :=
  Work.join start.l.l.l.l.l.l.l.l.l.r.r.l.l.r.l.r (by decide +kernel) part_lllllllllrrllrlrl part_lllllllllrrllrlrr

theorem part_lllllllllrrllrl : start.l.l.l.l.l.l.l.l.l.r.r.l.l.r.l.ok :=
  Work.join start.l.l.l.l.l.l.l.l.l.r.r.l.l.r.l (by decide +kernel) part_lllllllllrrllrll part_lllllllllrrllrlr

theorem part_lllllllllrrllrrl : start.l.l.l.l.l.l.l.l.l.r.r.l.l.r.r.l.ok := by
  apply Work.checked _ 0x72db1b18e66cc36c9b4366c6b358e6d0d986cd8e6687335a6d35a1ad0d99b8c0d99b370c6b46b693686e3339c7318d6b0db1b869b4d68d726b90d86b366039a69b4c6ccda4366e19a6a74b4d1b398d8b5366cd871a6a1ae356d0cd6ce18d68d6a5b526a399cc6731a9ad368d6c9ad43635b4e18d941aacd5aa0
  decide +kernel

theorem part_lllllllllrrllrrrl : start.l.l.l.l.l.l.l.l.l.r.r.l.l.r.r.r.l.ok := by
  apply Work.checked _ 0x1b366c3670d35c6cd867630eb16b4b90d7331c6ce6363986d9b1cc368d69ad8db06c76303669ad1ad366c1b4ce9397239726b439c6c73347670ce98e5c81ad66c1b38e5a6b1acd86ad3966b03b06b36366b0d69b1b386ccd69b0368d9c6b358d6b0706cd8bac5d272e44b5cb35893596b4d896b66486cd68db0d9a6b1ccd399a1ab4d66a0e5b358db035b35a36c1e435b1b46b36635ac1ae61ada70e0d9b1b3586b4d9b0798e398e67236b3619d62758b90e669cb1e638e6399c81b34d669b341b8e359ac72d39686b4d66b036cd81ad366c366cd0d69b1cb4d686b34d69b0359ad0da71acd668d6b06d8035a9ad474e8d399a35a6b40
  decide +kernel

theorem part_lllllllllrrllrrrr : start.l.l.l.l.l.l.l.l.l.r.r.l.l.r.r.r.r.ok := by
  apply Work.checked _ 0x1e5cc6c36b4d6b4360e9b50f38e6366c1b5b1ad8d6c1acdc075a7236e38d9b0dc700dc78e70f1ce0e7473873a3c9d035ac1b3359ae61cce4e66ce06c1ae71793689365ccb67121ce3c783c738739c1ce8f31d0e71d3a06d38d6c6b40d9b1b1b36635b30d9b31ad9835b039bc1b58738e70e71ce0db4c6b91adccd135c86e635a35b98e1ae60366c6c6d36366c06cd8dc9b9835b0d9c6cd86ce366c1b4d8d69b0d9b1ad3606b4d6803ce346b687535c1b4da8736669ccd0d9ab4d96836a6c35a6b40
  decide +kernel

theorem part_lllllllllrrllrrr : start.l.l.l.l.l.l.l.l.l.r.r.l.l.r.r.r.ok :=
  Work.join start.l.l.l.l.l.l.l.l.l.r.r.l.l.r.r.r (by decide +kernel) part_lllllllllrrllrrrl part_lllllllllrrllrrrr

theorem part_lllllllllrrllrr : start.l.l.l.l.l.l.l.l.l.r.r.l.l.r.r.ok :=
  Work.join start.l.l.l.l.l.l.l.l.l.r.r.l.l.r.r (by decide +kernel) part_lllllllllrrllrrl part_lllllllllrrllrrr

theorem part_lllllllllrrllr : start.l.l.l.l.l.l.l.l.l.r.r.l.l.r.ok :=
  Work.join start.l.l.l.l.l.l.l.l.l.r.r.l.l.r (by decide +kernel) part_lllllllllrrllrl part_lllllllllrrllrr

theorem part_lllllllllrrll : start.l.l.l.l.l.l.l.l.l.r.r.l.l.ok :=
  Work.join start.l.l.l.l.l.l.l.l.l.r.r.l.l (by decide +kernel) part_lllllllllrrlll part_lllllllllrrllr

theorem part_lllllllllrrlrlllll : start.l.l.l.l.l.l.l.l.l.r.r.l.r.l.l.l.l.l.ok := by
  apply Work.checked _ 0x1ce8e63636d8c6d986d3a0d66b0d6a4d5a6b46ac6cad395a356a1ad1d2359d2d15aacd5a5a28d5d3256b4a6c3671ccdb0d1b669872d69d18db2874ccd9a6a35a8eb15ccd6366351b6a5074b4e5a1ab526cadc666a3574a8e669a9a9d38b350d98d51d2cd4ad6a5a6d2c51b4e8b6a744aea5aa5360
  decide +kernel

theorem part_lllllllllrrlrllllrll : start.l.l.l.l.l.l.l.l.l.r.r.l.r.l.l.l.l.r.l.l.ok := by
  apply Work.checked _ 0x6d3a5ca6d2369d19ab998da30d693a6ccd275335691aa35d29ab519ab5a5356a30
  decide +kernel

theorem part_lllllllllrrlrllllrlrl : start.l.l.l.l.l.l.l.l.l.r.r.l.r.l.l.l.l.r.l.r.l.ok := by
  apply Work.checked _ 0x1b8d8d98d9b1ce3a706cd86b3a9d18da0dac7474e1ab998da3729d03666b4cd1ab50e66d8c6b986b4da1d3a3a70ecc761d4e83669ce343a9d19d4ea31ad06b4cd9b18d68d69ad0e99a6d8e8d1ab51cae94d681ccd35a668e56a0
  decide +kernel

theorem part_lllllllllrrlrllllrlrr : start.l.l.l.l.l.l.l.l.l.r.r.l.r.l.l.l.l.r.l.r.r.ok := by
  apply Work.checked _ 0x1cdb0e74371b83766c1bb381cf0db346d681ba3743b1e61e668eb01d938eccd1d43b26b9a6a1ce83a675276718eccd0e9c039b4738dc1b9b46c1ce746373630763b30e9b4371b86d636c0e71b1d8e8ea703b33474759a31ad69a8d9acd439874b936ccd1b586035a6b46c753a8ce9c639672c35a6b41ad35a3598e56a6b46b4c0d5b8e3986dc6474ec3a760ec75874ec0e9d1d383a9d691d63b306e3474e8d06ccb66c6e1b30d5ce8cd0e9d874d874e8e61ce361d3a8e9b4358e6606d4e36699ac6b436a71ab4d40
  decide +kernel

theorem part_lllllllllrrlrllllrlr : start.l.l.l.l.l.l.l.l.l.r.r.l.r.l.l.l.l.r.l.r.ok :=
  Work.join start.l.l.l.l.l.l.l.l.l.r.r.l.r.l.l.l.l.r.l.r (by decide +kernel) part_lllllllllrrlrllllrlrl part_lllllllllrrlrllllrlrr

theorem part_lllllllllrrlrllllrl : start.l.l.l.l.l.l.l.l.l.r.r.l.r.l.l.l.l.r.l.ok :=
  Work.join start.l.l.l.l.l.l.l.l.l.r.r.l.r.l.l.l.l.r.l (by decide +kernel) part_lllllllllrrlrllllrll part_lllllllllrrlrllllrlr

theorem part_lllllllllrrlrllllrr : start.l.l.l.l.l.l.l.l.l.r.r.l.r.l.l.l.l.r.r.ok := by
  apply Work.checked _ 0x6e38e6c6c6ce0e719ba37439b06ccd6c6837471ae668da878cd3c668da3a669cd8cd1ad41cce6399cc0d99a7334d61b33666c356a1b4db0d8f19cc6cd986b35a0e669b346ad1ce33998d6b0d69ad03666b346ad50396b649b35a31d335a9ad460
  decide +kernel

theorem part_lllllllllrrlrllllr : start.l.l.l.l.l.l.l.l.l.r.r.l.r.l.l.l.l.r.ok :=
  Work.join start.l.l.l.l.l.l.l.l.l.r.r.l.r.l.l.l.l.r (by decide +kernel) part_lllllllllrrlrllllrl part_lllllllllrrlrllllrr

theorem part_lllllllllrrlrllll : start.l.l.l.l.l.l.l.l.l.r.r.l.r.l.l.l.l.ok :=
  Work.join start.l.l.l.l.l.l.l.l.l.r.r.l.r.l.l.l.l (by decide +kernel) part_lllllllllrrlrlllll part_lllllllllrrlrllllr

theorem part_lllllllllrrlrlllrll : start.l.l.l.l.l.l.l.l.l.r.r.l.r.l.l.l.r.l.l.ok := by
  apply Work.checked _ 0x6b63d26e703b4369cd8ce91acd9a4750dc761b8ec1ad35b235b1b3606ba35ad8366d8735a0d96b4c66b36359ad0da606d68dac3735b06e60d7386b46b4d6a366a072d3665a8d59a9b2cb35a50db2669aad039c6d86ce1da8e86b64ce473335b1b346b50d6666b4d8d6730d693650da669b35cc398d9b84d60dad1d036e1b5369ad81b61b3969ad3643674e81b2e6c70d9a69ad4c359b86b53686b358e0d5cb1ab546b4d5ac30d9ad3346cd07339c8ea5b4d68c36636d46d686d698db0d6ac46cc6cb65a8d96a8d5a34359a6aad31accd4d5541ada366b60d98e726369b9873335b30d9a6b50733646d4d6cc8cd0d671b49a74a9b4b95335a950d6b4b31c72ab66ab5459610
  decide +kernel

theorem part_lllllllllrrlrlllrlrl : start.l.l.l.l.l.l.l.l.l.r.r.l.r.l.l.l.r.l.r.l.ok := by
  apply Work.checked _ 0x1db0e2dacd9b06d6c1e30e9d4732d99b0e96b53a078d6c61b1b2d9d43669a6cd8dad1b03666b1b33586b535ca8d6a6b540d6c6ad686cd6383d1ab54e96b521b03ad19cc69e33ad19c8d86b359ac5663666b352b4c0d5e3361b32e59a686b335ac708
  decide +kernel

theorem part_lllllllllrrlrlllrlrr : start.l.l.l.l.l.l.l.l.l.r.r.l.r.l.l.l.r.l.r.r.ok := by
  apply Work.checked _ 0x1b68e3ad61e0d9cce367341b35c6b6036d1b368d86d91b6366b435ac6b661d8ec0e6c73886b669a36a369c6b6635cc1b366366cc3b1d81b370d9b10366cc6b4d9b074d8d6c6c1ad8e6c399cc1b4d66cc37239b46c1b36760d9ce0d99cd8d86b4d9b06ccd98d69b03a6d87361b36359ac335b1ad8606cb3658d9b1669ccd9c2cd943659ad2c6cd8b353671b3859ad280d9a7366c3781b33663666e4d06ce358d68d9b0e6c66cd8da4d968738cda6c672836c6d680
  decide +kernel

theorem part_lllllllllrrlrlllrlr : start.l.l.l.l.l.l.l.l.l.r.r.l.r.l.l.l.r.l.r.ok :=
  Work.join start.l.l.l.l.l.l.l.l.l.r.r.l.r.l.l.l.r.l.r (by decide +kernel) part_lllllllllrrlrlllrlrl part_lllllllllrrlrlllrlrr

theorem part_lllllllllrrlrlllrl : start.l.l.l.l.l.l.l.l.l.r.r.l.r.l.l.l.r.l.ok :=
  Work.join start.l.l.l.l.l.l.l.l.l.r.r.l.r.l.l.l.r.l (by decide +kernel) part_lllllllllrrlrlllrll part_lllllllllrrlrlllrlr

theorem part_lllllllllrrlrlllrrl : start.l.l.l.l.l.l.l.l.l.r.r.l.r.l.l.l.r.r.l.ok := by
  apply Work.checked _ 0x1b71e0f1cd7307a3743db06dad980dc6e1b66a36c6d9a01e36e0dc74db0371e8d6d81d2e6b1e037646da86d6b660dcd6cc06b8d730db1ad9a1ad8d6cd0036f0f0f1e06e369ce439cda0f61bc1e3707b0de60dacd9a686d6c3ab580f1e1b68e700dc674d9b0e6c1cd74370dc6cd86b4d686cd6306f0db0d98de61b35cc1b5a36ad436d1b5a81b8dc365a803739d21b38d9d3a1b360772365e4738f1d68474db344dc4373874731ba8dd43b31d5a87698eb40e6356cb51ab65a86cd86c06cce78ed81b9c1ad0e7a1e1a6cdb661ab5b30367383a7519a0d9a66b9333ad4756a8738738c61adc668e3972666d5aa36ad50cd3500
  decide +kernel

theorem part_lllllllllrrlrlllrrr : start.l.l.l.l.l.l.l.l.l.r.r.l.r.l.l.l.r.r.r.ok := by
  apply Work.checked _ 0x6f0f0db68736d0738793ce0d9cd86ce6c1ce720378f06e707370dc39c37386e707339b0e66d839d31cc039cb99cc1e2d5b33640
  decide +kernel

theorem part_lllllllllrrlrlllrr : start.l.l.l.l.l.l.l.l.l.r.r.l.r.l.l.l.r.r.ok :=
  Work.join start.l.l.l.l.l.l.l.l.l.r.r.l.r.l.l.l.r.r (by decide +kernel) part_lllllllllrrlrlllrrl part_lllllllllrrlrlllrrr

theorem part_lllllllllrrlrlllr : start.l.l.l.l.l.l.l.l.l.r.r.l.r.l.l.l.r.ok :=
  Work.join start.l.l.l.l.l.l.l.l.l.r.r.l.r.l.l.l.r (by decide +kernel) part_lllllllllrrlrlllrl part_lllllllllrrlrlllrr

theorem part_lllllllllrrlrlll : start.l.l.l.l.l.l.l.l.l.r.r.l.r.l.l.l.ok :=
  Work.join start.l.l.l.l.l.l.l.l.l.r.r.l.r.l.l.l (by decide +kernel) part_lllllllllrrlrllll part_lllllllllrrlrlllr

theorem part_lllllllllrrlrllrl : start.l.l.l.l.l.l.l.l.l.r.r.l.r.l.l.r.l.ok := by
  apply Work.checked _ 0x75a3693a93973346cce6c6e0e67307334d672d1b1b32d4356b0356e8e8d90e71c6e8dd8366c39d1e1b306d9c8db0e9b61cda1b361d98e8ecc70d9b01d339d19b31a8ea71cccd4d5a06d4d86e6395a9ccd2365a360db46ceb4873d0734d1b335365a6365b363634c356a6ad26d669a43569b41b2d46d4ad4b555aa926ced236790f470db6631b6b861ba4da0db329b46d531b54da3698366c4d66b45d26cd8b472d3586d4cd3651b2b4d8d69355a86a8738cd39a6d1a68cd3667331ab519ab54d486b9c6b48d6b439b1a6cd1d8cd366835b46c6cda0e99ab51359a3699acd4d1b346a9ac0
  decide +kernel

theorem part_lllllllllrrlrllrrll : start.l.l.l.l.l.l.l.l.l.r.r.l.r.l.l.r.r.l.l.ok := by
  apply Work.checked _ 0x1dd16c96cd635aa23cb2d9990
  decide +kernel

theorem part_lllllllllrrlrllrrlrl : start.l.l.l.l.l.l.l.l.l.r.r.l.r.l.l.r.r.l.r.l.ok := by
  apply Work.checked _ 0x1e58eb582ecc70db91b9ce0ba751e0e66e7071ae8d6637601d4dce23cf0785b635b30f1c3b8781af270cd999b36353961af31c01f0f81d2b9ad1c7383c9ad1cda1cc6ccd58d71cc6ccd435b340e78b4e5ccc03acd1d6469b3669b3436cd83475b0eb263473358d8d7471cc7361ce8d8d4d69ac0d59b50e751c74b1b26ce353a356c35b311ab546cda8c35d1c4d696b63631b1e4e336a66c3a71cc6b0d66b1acd683959c6ab3586ab39c698d6a86cd8da740d58da975261acd8d99b136aa36699a9ab5533466ab5480
  decide +kernel
