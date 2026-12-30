module

public import PeakReview.Proofs.MixM4.Part0014

/-! Mixed root 4, leaves 293610 through 312676 of the proposed subdivision.
The unsigned trace checks both children even if an earlier guard could have closed their parent. -/

@[expose] public section

namespace StatePeaks.Proof.Mesh.Fast.M4

set_option maxHeartbeats 40000000
set_option maxRecDepth 32768

theorem part_lllrlrrllrrrrl : start.l.l.l.r.l.r.r.l.l.r.r.r.r.l.ok := by
  apply Work.checked _ 0x7e24f38dc31f1836cb661b36366c35a6cd81ad5b30d66cd86d681d9b31b583b4e0765b88d9a731e39c398f31c1ad363999a6ccd80db33661b363669cc366c6b4d80d99cf0c6cd8e71b06ccd98e733601b3366c39ad0da70dac786a3b46b5a3706e3660d9b1ce361b36366c7306ce8d69b3435b21b36399b0d69b360dac7186d99b30d9b1b3361ad8d66c0dad986b4d9b0e6b400d9b4f0dac70e3b4e1e4359b33661b36359b0d6cc1b39c35a6d0759b31ad683b4d80f349cd9b0ec394f168db46d68e1ce3900
  decide +kernel

theorem part_lllrlrrllrrrrr : start.l.l.l.r.l.r.r.l.l.r.r.r.r.r.ok := by
  apply Work.checked _ 0x7c2f84f61748fcb449de471ba3839c3ce363c718f31b38e701e7c803751c6e386c6cd1b36399b0d6c6ccd8365ad3a1ad90e9ad87a1b63886e731c36b1766c3b380e9d1d5a3b3036c6ae56873b06e8e0de471ba386ce439c6c78f0c6cd8e70e738731d8e06ad3668e566a9b38ce660d69d1acd8d6c072d8ec71b0d5b1b2e7035a6b3586b5a1e3c01eb164f8a8dd471b8e1b1b36356a6d0e6cd836c70e9ab61e1c86b33a6b61cdb073a8e8738d00d9e5a4d974ec374371c360f9643a9ab71e2687ca80
  decide +kernel

theorem part_lllrlrrllrrrr : start.l.l.l.r.l.r.r.l.l.r.r.r.r.ok :=
  Work.join start.l.l.l.r.l.r.r.l.l.r.r.r.r (by decide +kernel) part_lllrlrrllrrrrl part_lllrlrrllrrrrr

theorem part_lllrlrrllrrr : start.l.l.l.r.l.r.r.l.l.r.r.r.ok :=
  Work.join start.l.l.l.r.l.r.r.l.l.r.r.r (by decide +kernel) part_lllrlrrllrrrl part_lllrlrrllrrrr

theorem part_lllrlrrllrr : start.l.l.l.r.l.r.r.l.l.r.r.ok :=
  Work.join start.l.l.l.r.l.r.r.l.l.r.r (by decide +kernel) part_lllrlrrllrrl part_lllrlrrllrrr

theorem part_lllrlrrllr : start.l.l.l.r.l.r.r.l.l.r.ok :=
  Work.join start.l.l.l.r.l.r.r.l.l.r (by decide +kernel) part_lllrlrrllrl part_lllrlrrllrr

theorem part_lllrlrrll : start.l.l.l.r.l.r.r.l.l.ok :=
  Work.join start.l.l.l.r.l.r.r.l.l (by decide +kernel) part_lllrlrrlll part_lllrlrrllr

theorem part_lllrlrrlrl : start.l.l.l.r.l.r.r.l.r.l.ok := by
  apply Work.checked _ 0x7b233db118f4ea18
  decide +kernel

theorem part_lllrlrrlrrl : start.l.l.l.r.l.r.r.l.r.r.l.ok := by
  apply Work.checked _ 0x1e5d4e1539ad4786e385cb926ae568da8e5729b8d8b6711ab69c5a0da71ad58da82db951e1ba8e10fb3150
  decide +kernel

theorem part_lllrlrrlrrrll : start.l.l.l.r.l.r.r.l.r.r.r.l.l.ok := by
  apply Work.checked _ 0x7d9b172e4d9c8d9b02eccbb1726c17572d4da088
  decide +kernel

theorem part_lllrlrrlrrrlrlll : start.l.l.l.r.l.r.r.l.r.r.r.l.r.l.l.l.ok := by
  apply Work.checked _ 0x1b4fb10db97276247b321b728f640
  decide +kernel

theorem part_lllrlrrlrrrlrllr : start.l.l.l.r.l.r.r.l.r.r.r.l.r.l.l.r.ok := by
  apply Work.checked _ 0x1cbd870f319e63836c5b9723b06e5a36c3b1e4e5dc3837643a77186f20797203972725db1367173671b383b03766c43a9ab95a1b83b1721bc8dc37946e0de51b8397276237272731ce6c6c6ce703b8e36701cdc6c6b60f273839b36398dc6cd81d6c6cd86e37006b62dc71b3872dc706cd83966b91b386b4d63746db03671b4da39c0d9c6b86ccdd1c01cb4dc716cc8dc9749cdc370b9c6e10d6b46b4e57281e4f2396e1add1e1836753b20f29cadc9721ba806ccb9726c3972726cc767135b16e38dd1c36cc366c0dd9c439b46e0ec5c81ae4b9c6e874dab0f06b90dd1ae61c9acdb19a35a6d8d8e60d738c746cd9b86e0db303a9ad61b3a700d5cb94da1cba4d8e9ae7186ed21d2dac635c872e900
  decide +kernel

theorem part_lllrlrrlrrrlrll : start.l.l.l.r.l.r.r.l.r.r.r.l.r.l.l.ok :=
  Work.join start.l.l.l.r.l.r.r.l.r.r.r.l.r.l.l (by decide +kernel) part_lllrlrrlrrrlrlll part_lllrlrrlrrrlrllr

theorem part_lllrlrrlrrrlrlr : start.l.l.l.r.l.r.r.l.r.r.r.l.r.l.r.ok := by
  apply Work.checked _ 0x1cd68f6c439c6cbb17624d6b921ec9d40e5d88
  decide +kernel

theorem part_lllrlrrlrrrlrl : start.l.l.l.r.l.r.r.l.r.r.r.l.r.l.ok :=
  Work.join start.l.l.l.r.l.r.r.l.r.r.r.l.r.l (by decide +kernel) part_lllrlrrlrrrlrll part_lllrlrrlrrrlrlr

theorem part_lllrlrrlrrrlrr : start.l.l.l.r.l.r.r.l.r.r.r.l.r.r.ok := by
  apply Work.checked _ 0x1f62791764f2e48ba9d72444
  decide +kernel

theorem part_lllrlrrlrrrlr : start.l.l.l.r.l.r.r.l.r.r.r.l.r.ok :=
  Work.join start.l.l.l.r.l.r.r.l.r.r.r.l.r (by decide +kernel) part_lllrlrrlrrrlrl part_lllrlrrlrrrlrr

theorem part_lllrlrrlrrrl : start.l.l.l.r.l.r.r.l.r.r.r.l.ok :=
  Work.join start.l.l.l.r.l.r.r.l.r.r.r.l (by decide +kernel) part_lllrlrrlrrrll part_lllrlrrlrrrlr

theorem part_lllrlrrlrrrr : start.l.l.l.r.l.r.r.l.r.r.r.r.ok := by
  apply Work.checked _ 0x1e94e72e47b21cd5ca3d06e4e46b70d56cb60d9c6d8f00fad8c50
  decide +kernel

theorem part_lllrlrrlrrr : start.l.l.l.r.l.r.r.l.r.r.r.ok :=
  Work.join start.l.l.l.r.l.r.r.l.r.r.r (by decide +kernel) part_lllrlrrlrrrl part_lllrlrrlrrrr

theorem part_lllrlrrlrr : start.l.l.l.r.l.r.r.l.r.r.ok :=
  Work.join start.l.l.l.r.l.r.r.l.r.r (by decide +kernel) part_lllrlrrlrrl part_lllrlrrlrrr

theorem part_lllrlrrlr : start.l.l.l.r.l.r.r.l.r.ok :=
  Work.join start.l.l.l.r.l.r.r.l.r (by decide +kernel) part_lllrlrrlrl part_lllrlrrlrr

theorem part_lllrlrrl : start.l.l.l.r.l.r.r.l.ok :=
  Work.join start.l.l.l.r.l.r.r.l (by decide +kernel) part_lllrlrrll part_lllrlrrlr

theorem part_lllrlrrr : start.l.l.l.r.l.r.r.r.ok := by
  apply Work.checked _ 0x6fd127e9ad87a1b4e112ee392e98db51ad68dc1d38d987670f20e9cb2e72681e9e6107f5121d3c55cd72b0e2e50f04
  decide +kernel

theorem part_lllrlrr : start.l.l.l.r.l.r.r.ok :=
  Work.join start.l.l.l.r.l.r.r (by decide +kernel) part_lllrlrrl part_lllrlrrr

theorem part_lllrlr : start.l.l.l.r.l.r.ok :=
  Work.join start.l.l.l.r.l.r (by decide +kernel) part_lllrlrl part_lllrlrr

theorem part_lllrl : start.l.l.l.r.l.ok :=
  Work.join start.l.l.l.r.l (by decide +kernel) part_lllrll part_lllrlr

theorem part_lllrrllll : start.l.l.l.r.r.l.l.l.l.ok := by
  apply Work.checked _ 0x7e13a8d66cb1ab51b58dad0d9b581bc70f4d81ad35a361b4b94e8d69ab1b46b62d86b638e5c06b4ad9935a56cb64c86cda6c366b0db46c6da0e676368ec0d699b5361ad86b366c366c0d69b0d69ad06e715a36c3636b46c6c1acd635b95b48c6c356b1ab7296836a6c6d626b5358d6b106cab539b1b1cc5ad4d88d9ad2d64366b1b31b32d46cd60d696b49b2d9836569b4e2d46ccd36626cd5366ac1d3a0db1b1b256d3639c29ccae64e54d6696b261b1b2ad4d5ab2360eb70d8d9a9a1aa73a366351b2cd66cd0da64d5b61cc80dae363998b66ad13999a96cd9c3588b59b51ad6136b45753a2365b2c71ad5926cd68b744d5a6ad44355a69ad329ab366a1b5386b53a2d1aad8d4d596a6b280
  decide +kernel

theorem part_lllrrlllr : start.l.l.l.r.r.l.l.l.r.ok := by
  apply Work.checked _ 0x7a33b1c6d8e61e2d9366cad9461acad35d303b0d9b16b49b3636366c3666cd81b2d93555aa66b3581b8eb40d69ad1d968d35a4b666a46c6cb64d5699b360d96a6b35a0e60
  decide +kernel

theorem part_lllrrlll : start.l.l.l.r.r.l.l.l.ok :=
  Work.join start.l.l.l.r.r.l.l.l (by decide +kernel) part_lllrrllll part_lllrrlllr

theorem part_lllrrllrl : start.l.l.l.r.r.l.l.r.l.ok := by
  apply Work.checked _ 0x6d3996cc3b42d9b0d5ae4a6ad96c946ad5536aa18ec716cd1b2d635b0da760e98d9c6da06e64da996b536c39069b5a361b536a369b4362b55a9aad6946ab5356ca1b3614da9b45b4da26b45ab5356ca356a6b50d9b0a3671b1b15ab535aa369d0d9b0a732cd4b69b1cc6cd850dc6e0356732d3586d5a85b4da1b538b646d68d8b9936716a35c9acd85b6326d8e32d9c436999b29ad32e6369c5a836355a5b38b4e6589ab55a436596cad926ae999a19b54e20da719aa6ad9694d6acd0e9c365a1aadaa71a7320
  decide +kernel

theorem part_lllrrllrrl : start.l.l.l.r.r.l.l.r.r.l.ok := by
  apply Work.checked _ 0x6ad356ac35cad4398d6acd46d468ea66d95a3a1b361b2b5355a3966b8b91355a6a6cad4e656835b46d5036a717326cd4ec35a6c3718d59ab4d51b5a1cc0
  decide +kernel

theorem part_lllrrllrrrl : start.l.l.l.r.r.l.l.r.r.r.l.ok := by
  apply Work.checked _ 0x1ad98cae54dac715b28d955aa6cd8d9b0d68adb3194355a6ab1ad355aa0d669aad395686ad9a836c715aa732b51acd9a36b0b9935a6d173226ab3558db195aa6ccad506b4d566ac36b40d66caad551b586b4d68d686cd56a8ec366b1b06cd8d634b5a64d6c9ad36685b63622d9ccb5362d99b191356a6b4d8b9916cd996a236995aa732b51aab54d6b195cca1aacd56359aad00
  decide +kernel

theorem part_lllrrllrrrrl : start.l.l.l.r.r.l.l.r.r.r.r.l.ok := by
  apply Work.checked _ 0x1b366c96b2335359b2d4ad6c9475835b4ae51b26cd6a56b28ec0db1d1b968d85ccd989acd62d6cb4635a5b35622d9a6b61acd9b046ab4db19d8e61b36c16d8d35ac6b086d36358d68b65a9b0d9b1ad3586cd359b05ad68db08d66d8cd98d66a2d9b1ad1ad106cb4d6ad486ce62d6c4d66d1ad585ce22d69b1ad36c70d9b0536746b5856ce29b6368ad946cd92b5a535a6d86cd9a15b8da280
  decide +kernel

theorem part_lllrrllrrrrr : start.l.l.l.r.r.l.l.r.r.r.r.r.ok := by
  apply Work.checked _ 0x1d336c70ad9b14d9b1ad586cd8d66b056d3b0d6b428d6c56b4a6d8e35ac760ae6763850d6c761acd6c15b8d8a6b4d9b0d9ad0adb1c51b2d92b5a5359ac6d686cd8d9ac15ad3b0d9ad82835c5729b38ad51b2b5366c56e28732b4d568d656a9b8e2b650359b361ad9a16d389b4d8b9916acd63672b4359b1acd582d66d86b5a1356b49ad916b5a36889ad68da2e64d9c5b22d9b1acd61ad366c16b58da26b535a2da7111ccad3558d71b457329d38ad50d5669b4e2b54d9580
  decide +kernel

theorem part_lllrrllrrrr : start.l.l.l.r.r.l.l.r.r.r.r.ok :=
  Work.join start.l.l.l.r.r.l.l.r.r.r.r (by decide +kernel) part_lllrrllrrrrl part_lllrrllrrrrr

theorem part_lllrrllrrr : start.l.l.l.r.r.l.l.r.r.r.ok :=
  Work.join start.l.l.l.r.r.l.l.r.r.r (by decide +kernel) part_lllrrllrrrl part_lllrrllrrrr

theorem part_lllrrllrr : start.l.l.l.r.r.l.l.r.r.ok :=
  Work.join start.l.l.l.r.r.l.l.r.r (by decide +kernel) part_lllrrllrrl part_lllrrllrrr

theorem part_lllrrllr : start.l.l.l.r.r.l.l.r.ok :=
  Work.join start.l.l.l.r.r.l.l.r (by decide +kernel) part_lllrrllrl part_lllrrllrr

theorem part_lllrrll : start.l.l.l.r.r.l.l.ok :=
  Work.join start.l.l.l.r.r.l.l (by decide +kernel) part_lllrrlll part_lllrrllr

theorem part_lllrrlrl : start.l.l.l.r.r.l.r.l.ok := by
  apply Work.checked _ 0x774e8e3a74466d6c9ad91ab5a1ad935a36830fa5d2336b98b5b1183c7a1d3333569b39c7380ea749d4e4666b4e9d1d91e7066c366b13969d4e8e71b0b46cd88e5c9b2d90ea749d4e91cb9397201ce8e9c5d2738b919cce66cd18dc36c399b4c4d9b1c74ea23a745d2738e3a900
  decide +kernel

theorem part_lllrrlrrl : start.l.l.l.r.r.l.r.r.l.ok := by
  apply Work.checked _ 0x778be11b619cad9355b32363616f85a36b436c4d672b46b371686cd6826d8b64b66c6da14e716c66b535a8ba7130d8d59738d326b659a84cd9b1dc1738f426b536a39d0d5a9ad60cd9ac6cd961b3636673061ad39672c1d3a86cd8d8ce7198d9c6c731b39c3670e6c0e7436c1e503b33964d6b22da744ec8d969b338b645acd6c272b6435aa6d4731cb46ccd2e672d13596ccd922d6c6d13656c80
  decide +kernel

theorem part_lllrrlrrrl : start.l.l.l.r.r.l.r.r.r.l.ok := by
  apply Work.checked _ 0x6cd9369b0d9b0d6b16b589ab35635cb11b4d835b16b627336b18b66c436a6d1ad4dac1b361ab353566cad0d59b2b4d58367072d39a369b0d6cb17589acd968b5b2c46d39c80
  decide +kernel

theorem part_lllrrlrrrrl : start.l.l.l.r.r.l.r.r.r.r.l.ok := by
  apply Work.checked _ 0x1b362d93671b4e16cd88b5a6c6b536366c14d9b15ad8a6d8da35ac6d82b99d3851ad2b65399cc56cd8a0d95a6b62b651ab3656a1b2b5366c56ca3569ad2b65036c6d1ad8db05b3626ad935a8b6c6d11b4d36c6d0b66c4da66cda86c5b4d366d086cd35b0d66cd82d69b50d6cd1ad617388db1b61ad636c16ce626b2d6b1356ad22d6b61ad6106c6cd8b64e716a2d9b1b1ad4dc39c14d9c56ca6cad1b362b5b14d6c6d15cca03d38669e8e2c6d1e58cea71a3a1ad8b5a4d9cc6b616ce623e8f06399b316b4d86d4ce6366b1b3582d9c6d3a11b35a9ad16b6483569ad4d8d90d69726cd8b691ea70c6b62d9366c5b388e66ada35a186cd80
  decide +kernel

theorem part_lllrrlrrrrr : start.l.l.l.r.r.l.r.r.r.r.r.ok := by
  apply Work.checked _ 0x6b62d935b16cd88dce18d9b16c9b362d9b11d2e4d6c5ad8835b0d99b2d86e586ccd96c366cb06d0d6c6b61b8d8d6c19ce8f1c31cce70b5a6c35a6b3645b36235b16cd89ad8db0b66c41ad3a5a86cb635b16c8d969d2d90d9b1b1ccb986d2d366c5b20d9b035a9a9ccf26399b9d0c399e98c1ab5a356b43969b962d1ab5395a80
  decide +kernel

theorem part_lllrrlrrrr : start.l.l.l.r.r.l.r.r.r.r.ok :=
  Work.join start.l.l.l.r.r.l.r.r.r.r (by decide +kernel) part_lllrrlrrrrl part_lllrrlrrrrr

theorem part_lllrrlrrr : start.l.l.l.r.r.l.r.r.r.ok :=
  Work.join start.l.l.l.r.r.l.r.r.r (by decide +kernel) part_lllrrlrrrl part_lllrrlrrrr

theorem part_lllrrlrr : start.l.l.l.r.r.l.r.r.ok :=
  Work.join start.l.l.l.r.r.l.r.r (by decide +kernel) part_lllrrlrrl part_lllrrlrrr

theorem part_lllrrlr : start.l.l.l.r.r.l.r.ok :=
  Work.join start.l.l.l.r.r.l.r (by decide +kernel) part_lllrrlrl part_lllrrlrr

theorem part_lllrrl : start.l.l.l.r.r.l.ok :=
  Work.join start.l.l.l.r.r.l (by decide +kernel) part_lllrrll part_lllrrlr

theorem part_lllrrrlllllll : start.l.l.l.r.r.r.l.l.l.l.l.l.l.ok := by
  apply Work.checked _ 0x76b46ab46c6e356360d4eb4d636a363566b1b06a8d666a6ccd3a5a6b1b306c9b2d3569b34d60d990
  decide +kernel

theorem part_lllrrrllllllr : start.l.l.l.r.r.r.l.l.l.l.l.l.r.ok := by
  apply Work.checked _ 0x738ad4d6c355ca6d0d9c6cd86cd87358e6c36706b4d91d1ce3566c366c366c738365b26cc2359a6b3474b5b1c0e71b39c370d9b0d69c64d99cc69ad38c8738d65ac83699b49ad33660d5696a9b398d6c359c6c365b31b30b6c6c6b46b5a311d6c3d0d5a96b486d9b30e6699b3326b2d2366b06ad4cd6a4d699b380d5a96cd1b36356a366a86e1ab52d6366669aa6cc39c1cb91a738d668d8e5ac6b60e5361b32d4d68d9ad0d9b1b360d8b59b1b3586cd8d9b073135a5aa6ccd9856b4d5a8a366c6c6b34696ccd8d98d49acd99a2b5ac506e1ad365a8e70e6ad1b833396b1ad86d8db066366c6cc6cda1cc9cd4d8d91b5a2b7146cb364d4b569a936c572839c0
  decide +kernel

theorem part_lllrrrllllll : start.l.l.l.r.r.r.l.l.l.l.l.l.ok :=
  Work.join start.l.l.l.r.r.r.l.l.l.l.l.l (by decide +kernel) part_lllrrrlllllll part_lllrrrllllllr

theorem part_lllrrrlllllr : start.l.l.l.r.r.r.l.l.l.l.l.r.ok := by
  apply Work.checked _ 0x6b64d7235b89ad90e71ce0d98d966c9ab1b2cd935986cd835b1d1b35872e46e8c6cd98d6c3669b360d66d8e1c9b39c30e5ad86b62d6c40e56a72b94365b26cb646cb5365b21b363746e81b3c71e381ad334d98d99a6cc366c1acd68d6b0e5b23a5ad0d5a6ad46b4d5a86cd8cd9ac46ad6356c35a5b6206cae64d695ad9320dce39c2e651b9725a86c6e71ce168db2d0d835a6cd98e1ad35b9728c6d06d9368dac4da9b46d620
  decide +kernel

theorem part_lllrrrlllll : start.l.l.l.r.r.r.l.l.l.l.l.ok :=
  Work.join start.l.l.l.r.r.r.l.l.l.l.l (by decide +kernel) part_lllrrrllllll part_lllrrrlllllr

theorem part_lllrrrllllr : start.l.l.l.r.r.r.l.l.l.l.r.ok := by
  apply Work.checked _ 0x7978f0738759a8d3c43a63ade38bc507740eb4eec7036e40d557e38b4d5e3c1d06b35878f0771ca3a8d9c47934e9334ecb535a6cd06b4e0d5759b3343ada00ec741d5ce38fa1c60ecd40
  decide +kernel

theorem part_lllrrrllll : start.l.l.l.r.r.r.l.l.l.l.ok :=
  Work.join start.l.l.l.r.r.r.l.l.l.l (by decide +kernel) part_lllrrrlllll part_lllrrrllllr

theorem part_lllrrrlllrll : start.l.l.l.r.r.r.l.l.l.r.l.l.ok := by
  apply Work.checked _ 0x6b958dad8366699b8e366b468d686c35c3566d337135513568d959ce32d46cd8d6c1b39c370dc6cd86b60d9a366ce1ce1ce366ac366c1b343741aad663a746c1ace39c6c9b1b39c31acc9ce370d98d9c730e5990e6b53341ab4d5a0d9a66cd8da6d46c31b2eb11b31ad2da4d1b336536356933355a6a5899ad32d8d5b1cad51cda4335a65ad1b36356a366b486c3d45c8d6399b319ce399c31d8ba46b0d6c6ab51b5a46ad4d68d99a1a6cd99356a36c8d66c6cd60d866b4b658d99ac2d696ca6ccd984d1b3364d9c6d30d8d666a6ab359a18d8360ece4cd91a6b4b4d666b230
  decide +kernel

theorem part_lllrrrlllrlr : start.l.l.l.r.r.r.l.l.l.r.l.r.ok := by
  apply Work.checked _ 0x1aad9a4e5c8d698d96b631b23a5b49b91cc6b4b67313696cd6235a0da8d9b266e39c4d61cce706b31cb8e4d35a5b1ad31a35b06b62d6c4e5c8d98e6731a7336635b06b39c68b59b3636186b4e96b6206b4d5a0dcbc4b7146d725a16e5cc5d2e988dcb92d7243835a9ad2d6b311b4ec8da5d20
  decide +kernel

theorem part_lllrrrlllrl : start.l.l.l.r.r.r.l.l.l.r.l.ok :=
  Work.join start.l.l.l.r.r.r.l.l.l.r.l (by decide +kernel) part_lllrrrlllrll part_lllrrrlllrlr

theorem part_lllrrrlllrrl : start.l.l.l.r.r.r.l.l.l.r.r.l.ok := by
  apply Work.checked _ 0x1d5d8ce479c38e60ea33b34d472a744e66ce4f0e4d69a66b1b35235e31ccc6b4b6366c3671b3663873603729b54da1e57708eab66475680d75a1ad369b40d5cea369acd68363c46b4ee0dc339ae1ad46cc9b2d91ad36211d9e3782ec3b361d9a1b63536c6a1ce3681f8785d27538d9a9db03a673807e28f651ea0f381eb3660f38f1c0d9b1d8ec3a7407534d5acd8d66c0eb60e74743798e87b31c1ab50ebc478738d3668b5a6a6b6351cce6235a71b346ad6359a0759c5b353689b36399ac03b2d1d2d1e2b4d66c71c73626b8e9ad1c800ea7a5bc20
  decide +kernel

theorem part_lllrrrlllrrr : start.l.l.l.r.r.r.l.l.l.r.r.r.ok := by
  apply Work.checked _ 0x1ab738f1c39c74c39c7381e718794eca3569b659b6306b6ad35b87600e76b4d6803e99c8f60f38783ac3a5eb37387303ab8f1c681f90f500d9b1b95a37a4ea750f473d02dd1b374106b4dc6e73873705d37437a080de53972366e474ec80
  decide +kernel

theorem part_lllrrrlllrr : start.l.l.l.r.r.r.l.l.l.r.r.ok :=
  Work.join start.l.l.l.r.r.r.l.l.l.r.r (by decide +kernel) part_lllrrrlllrrl part_lllrrrlllrrr

theorem part_lllrrrlllr : start.l.l.l.r.r.r.l.l.l.r.ok :=
  Work.join start.l.l.l.r.r.r.l.l.l.r (by decide +kernel) part_lllrrrlllrl part_lllrrrlllrr

theorem part_lllrrrlll : start.l.l.l.r.r.r.l.l.l.ok :=
  Work.join start.l.l.l.r.r.r.l.l.l (by decide +kernel) part_lllrrrllll part_lllrrrlllr

theorem part_lllrrrllr : start.l.l.l.r.r.r.l.l.r.ok := by
  apply Work.checked _ 0x79538adad1b5a1b2b66b471b35ac38359ac356b99d3a0ce6b46ad359ad81ce072d36c581eb41b5a3ad0edad071c9b34738fa1f40eb50e7668743966c0d83d68eb4366d69b5071ce36b9875cc0f306da2d9369b645a1bd4e0e35d6c3b607383ad16c9b64db22d03d1c3b2d91cf837a0eb1c3b346c935a99b3606d96c8d9b1cc6d98d1ad4cd9b01b3700
  decide +kernel

theorem part_lllrrrll : start.l.l.l.r.r.r.l.l.ok :=
  Work.join start.l.l.l.r.r.r.l.l (by decide +kernel) part_lllrrrlll part_lllrrrllr

theorem part_lllrrrlrllllll : start.l.l.l.r.r.r.l.r.l.l.l.l.l.l.ok := by
  apply Work.checked _ 0x6b54d96c8d3a6b6462d5a5ab526ad34e719ccc6b41c5ad5a93596cb530d89ca8d66cd86d6869b58e346e2d91ad358d5a9ad0d9b1b360d9366c6b361b4d686c8ea6b6456da8833719b25d356c8e2db4649cccd358dad1b1b27331b2e418
  decide +kernel

theorem part_lllrrrlrlllllrl : start.l.l.l.r.r.r.l.r.l.l.l.l.l.r.l.ok := by
  apply Work.checked _ 0x6b52b56cc64d9b16b356235a5b3626d35a435acd1b46c9b4da236cc71acc6b46b4d6316cd8d4d689b336369b3436a6ada0d96c9ab644d9ad61b87384359ac6b35a1b35a86d8e1ad369a36a741ab2d4d9ac635a9a6cd68366b46d1cc9ad3620d6b49ad90
  decide +kernel

theorem part_lllrrrlrlllllrrl : start.l.l.l.r.r.r.l.r.l.l.l.l.l.r.r.l.ok := by
  apply Work.checked _ 0x6cb5a6365b30
  decide +kernel

theorem part_lllrrrlrlllllrrrl : start.l.l.l.r.r.r.l.r.l.l.l.l.l.r.r.r.l.ok := by
  apply Work.checked _ 0x6acd9c72366356cd8d986cc8d59ab1d3360d569ab46e58d46b4da359b40d66c6ce393586cd6a1ab5356a1ad5b0d8da6d036669b1a6b4b4d9b186acd356366d1c1b36364d663a69cc3729ce0d99b31b336613966d1ab61cd1ae4d6c20
  decide +kernel

theorem part_lllrrrlrlllllrrrr : start.l.l.l.r.r.r.l.r.l.l.l.l.l.r.r.r.r.ok := by
  apply Work.checked _ 0x1b4d6c370d98e5b1b360e71b346b4c6b66c36c0d5b8d8d86ad9b1b30365a6c5ab535a26cb64d8b5a6c43999b38c6d334d9b1cc1b58dccc1b32d9936696cd883599ac6ccd35b0e666cc1b38d3635b1b386b341ab64d96c89b33639b1ac35a733360ec9ab644355d9b0ecc1ce1b334da1b32d9935a35a6b4356a6c26b66c3730e6356a356a6c6b3586cd846b33535a366c66cd30d6c6ab543b361d86ce3635a1ce36666b035a5cc6cce60b6c6ce1b338738d56b06ccd398e69ce06b2d663666cc20
  decide +kernel

theorem part_lllrrrlrlllllrrr : start.l.l.l.r.r.r.l.r.l.l.l.l.l.r.r.r.ok :=
  Work.join start.l.l.l.r.r.r.l.r.l.l.l.l.l.r.r.r (by decide +kernel) part_lllrrrlrlllllrrrl part_lllrrrlrlllllrrrr

theorem part_lllrrrlrlllllrr : start.l.l.l.r.r.r.l.r.l.l.l.l.l.r.r.ok :=
  Work.join start.l.l.l.r.r.r.l.r.l.l.l.l.l.r.r (by decide +kernel) part_lllrrrlrlllllrrl part_lllrrrlrlllllrrr

theorem part_lllrrrlrlllllr : start.l.l.l.r.r.r.l.r.l.l.l.l.l.r.ok :=
  Work.join start.l.l.l.r.r.r.l.r.l.l.l.l.l.r (by decide +kernel) part_lllrrrlrlllllrl part_lllrrrlrlllllrr

theorem part_lllrrrlrlllll : start.l.l.l.r.r.r.l.r.l.l.l.l.l.ok :=
  Work.join start.l.l.l.r.r.r.l.r.l.l.l.l.l (by decide +kernel) part_lllrrrlrllllll part_lllrrrlrlllllr

theorem part_lllrrrlrllllr : start.l.l.l.r.r.r.l.r.l.l.l.l.r.ok := by
  apply Work.checked _ 0x6b5a4d9b1a8d69ad361b568369c66c8e667331b636398d67306b4e66738d06cad6535a5b321acb56cc68d69b46ab4d681ad369b0dab43744dad1c6c0d69b361ab66c1b5386cd8e706acd63967331a8d9b1b360d66c6b4da1b4d5a0dad1c6e1b4d80dd0d6a6d1b1ad1ab553596a35aa6d0e65ce21cccd9356b49b61cc6cd8d818d96a5b6a2dc49ab3636719a9ac16cb564d5acd08
  decide +kernel

theorem part_lllrrrlrllll : start.l.l.l.r.r.r.l.r.l.l.l.l.ok :=
  Work.join start.l.l.l.r.r.r.l.r.l.l.l.l (by decide +kernel) part_lllrrrlrlllll part_lllrrrlrllllr

theorem part_lllrrrlrlllrll : start.l.l.l.r.r.r.l.r.l.l.l.r.l.l.ok := by
  apply Work.checked _ 0x1b9725cb988dad0b6ae673144
  decide +kernel

theorem part_lllrrrlrlllrlrl : start.l.l.l.r.r.r.l.r.l.l.l.r.l.r.l.ok := by
  apply Work.checked _ 0x6d38d8cd66365b31b3634d6a0d96cc6cb5982d6a6b4d686cd5b306b4d6a139c5b36236671b4d6366c1ad335a6365b26c6b4d681b333635b0d6cc730d69c6cd86b4d8d69b01b36366c1ca3666cc6cd8d8d5a86b4d5ccc1ad9356c85ab56a63669acd826ad6935ab4362da6c6c46cccd635b0db31a6d0d69b1ad361b36360e356c6ad86b51b2d98d6135696b26ad36359ccd06d35b216ab64d9ab58369b420ea6b590
  decide +kernel

theorem part_lllrrrlrlllrlrrl : start.l.l.l.r.r.r.l.r.l.l.l.r.l.r.r.l.ok := by
  apply Work.checked _ 0x75365b48
  decide +kernel
