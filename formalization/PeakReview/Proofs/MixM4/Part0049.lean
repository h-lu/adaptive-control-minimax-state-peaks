module

public import PeakReview.Proofs.MixM4.Part0048

/-! Mixed root 4, leaves 962439 through 981986 of the proposed subdivision.
The unsigned trace checks both children even if an earlier guard could have closed their parent. -/

@[expose] public section

namespace StatePeaks.Proof.Mesh.Fast.M4

set_option maxHeartbeats 40000000
set_option maxRecDepth 32768

theorem part_llrlrrrlrrlrrllrrrlrrrlrllrr : start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.l.r.r.r.l.r.r.r.l.r.l.l.r.r.ok := by
  apply Work.checked _ 0x6d2dac64d9b16a39969ae646c9b4d69ad03665ad3668c9cb6991b362d6cc6c4d66b47320da9acd6c1b61ab51b52b5b344d5ca1ccce6730d6b1ad690e9acd66c0e5728da9acd3596c1da86e2cdc580d99b362da1b6a46cd63356cd88d99ad35cc8da81ad4d68db169cd0da95b629ae51ab94db1680d96ad49b2d5a91b86ad694d5ad28dc0d59ad4727359ad41cd59ad43c1b362da9b1399d2e1c8e666ccb986cd89cd59ad4072da935a39a6b62c35b31a6ccd65cc272b6a4738dac4d681b93396acd6a38790db16734736386b4db168d6c59cd901ad2e5c935a5ce2e712370d95ce29b2b9c6e191b80
  decide +kernel

theorem part_llrlrrrlrrlrrllrrrlrrrlrllr : start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.l.r.r.r.l.r.r.r.l.r.l.l.r.ok :=
  Work.join start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.l.r.r.r.l.r.r.r.l.r.l.l.r (by decide +kernel) part_llrlrrrlrrlrrllrrrlrrrlrllrl part_llrlrrrlrrlrrllrrrlrrrlrllrr

theorem part_llrlrrrlrrlrrllrrrlrrrlrll : start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.l.r.r.r.l.r.r.r.l.r.l.l.ok :=
  Work.join start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.l.r.r.r.l.r.r.r.l.r.l.l (by decide +kernel) part_llrlrrrlrrlrrllrrrlrrrlrlll part_llrlrrrlrrlrrllrrrlrrrlrllr

theorem part_llrlrrrlrrlrrllrrrlrrrlrlrl : start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.l.r.r.r.l.r.r.r.l.r.l.r.l.ok := by
  apply Work.checked _ 0x6b4da36d89c35a6d1ad3b20d9ad1b360e4d6cc9ad46b69365a1ad94d6a35cc9b62e41b366c366b41a3a9d1b58ea1b3619ad35a35a6d90d69ad1b2d368366c6cd830db362761b6c386b4db236cd89e06cd8da6c366cd81d386b67384da5b23569ad46cd89b35b26b40e5b3989b362d91b362d9cc4db1b20d9b1ccb5365a86cd8d69ad03a741e4ce9b0dcb19e4d839365a6db11b5a9ad0ec1b62e4d68d9c9b66b01ad35a6d0d9b3607380
  decide +kernel

theorem part_llrlrrrlrrlrrllrrrlrrrlrlrr : start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.l.r.r.r.l.r.r.r.l.r.l.r.r.ok := by
  apply Work.checked _ 0x6d3a3b1c35a6d1b5b138366cd86cd83a635cc9b2d1b362dc4d9b3621ad9935a8d7349b2e41b366c366cd818e9c753a1b4d8672d36c8db362760d69ad1ad36c8366b46cd830db35871d8e1b4ec36b58706cd8da6c366c6d3607386d362dc4d9b36235ab1b3626dab0396cd9c26d8b646ad35a8e71366d3620d66b1b2cd61b3639969b2d031d34d9b30e99d35b02d9b3626e1ba31b2d36b62366b35a1b81ad35a35a6cd810
  decide +kernel

theorem part_llrlrrrlrrlrrllrrrlrrrlrlr : start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.l.r.r.r.l.r.r.r.l.r.l.r.ok :=
  Work.join start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.l.r.r.r.l.r.r.r.l.r.l.r (by decide +kernel) part_llrlrrrlrrlrrllrrrlrrrlrlrl part_llrlrrrlrrlrrllrrrlrrrlrlrr

theorem part_llrlrrrlrrlrrllrrrlrrrlrl : start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.l.r.r.r.l.r.r.r.l.r.l.ok :=
  Work.join start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.l.r.r.r.l.r.r.r.l.r.l (by decide +kernel) part_llrlrrrlrrlrrllrrrlrrrlrll part_llrlrrrlrrlrrllrrrlrrrlrlr

theorem part_llrlrrrlrrlrrllrrrlrrrlrrlll : start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.l.r.r.r.l.r.r.r.l.r.r.l.l.l.ok := by
  apply Work.checked _ 0x1ad2d66ad1365b3623369b51366c5ab9935a31ccb5a6d1871ada4d6b488cd9c5a6cd8b6471ad32d94d9b1b1b36196d368a1ab9935a8e36699b349ac1ce1ad2d5ab0d95aa26d8d8cdc6b18dc5cdc2336c6b61b8db07173639c362735a366b42b59b1b4d6850e716ce2732f1c466b6c370d39c6b8730d9ad1b45b35a35b08c3a6e435a5ab35686b4b56b1118
  decide +kernel

theorem part_llrlrrrlrrlrrllrrrlrrrlrrllr : start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.l.r.r.r.l.r.r.r.l.r.r.l.l.r.ok := by
  apply Work.checked _ 0x1acd62e715a74d8ad0d9ac5ccb39c5a23371b44d5a9b16d362b66c5356a1ad362d9c5b389ad119b5a35b488b69ad1b35a15a9b2d6365acc2b51acd8d6c6cd82b714d99ad3619738a1b35a36c2d35b386b985c8cd9b1b1b363619738a6cd8d68d9b1b360cb71b68506e1ad4d5a8d696ad426ccd9b0adb14d95b28d6c65cc9ad8ae50d9b61adc1738d70c6cb9c45b335ac6b432d9cc71369cd615acd9a28374356a6ad586b4b566ac118
  decide +kernel

theorem part_llrlrrrlrrlrrllrrrlrrrlrrll : start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.l.r.r.r.l.r.r.r.l.r.r.l.l.ok :=
  Work.join start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.l.r.r.r.l.r.r.r.l.r.r.l.l (by decide +kernel) part_llrlrrrlrrlrrllrrrlrrrlrrlll part_llrlrrrlrrlrrllrrrlrrrlrrllr

theorem part_llrlrrrlrrlrrllrrrlrrrlrrlrl : start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.l.r.r.r.l.r.r.r.l.r.r.l.r.l.ok := by
  apply Work.checked _ 0x1d5a36371b0db1f260daad2d91b39c69cb0d9cb340da5b3626b4d8b66b1cc46b36399ae0da96cd9c21ae4e5b32369ada41b6c6c39b38e6366c6d80da6c6c6b64dc8dc0d35b4d1b33931ab98dad1cd0d9c6c6cd8db061a372ce6686ce369b0d9b381b1d35a6b1b360d80d9b63631b36cd81b8d8d86d366c3b1e6074e8db1d0d9b0d6d3a369c35b3a03666cd8e636c359b3340dc6c6ce61b46d8d9b1b38e63671b00e5ac9cd62d5b4c6c46e4d96cc6b47321b4e5ad88d9b900
  decide +kernel

theorem part_llrlrrrlrrlrrllrrrlrrrlrrlrrl : start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.l.r.r.r.l.r.r.r.l.r.r.l.r.r.l.ok := by
  apply Work.checked _ 0x1b3636636cd834e99b6386cb69c35c8369b36398db07359b3340d9b19ad8db0d6c6d8346d9b0da6cd8e636c035b27362d5cc646d35b31ac6c86d35b2366d03a5cccda71b0da1e4733a70e8d96d386b66d0733369c730396b36668e06cd8b694e666ce2e61a359b4cd1ad35a1cd66b40e6c5aba6326d98d8b6a646b6635a364d66d3346b9935a00
  decide +kernel

theorem part_llrlrrrlrrlrrllrrrlrrrlrrlrrr : start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.l.r.r.r.l.r.r.r.l.r.r.l.r.r.r.ok := by
  apply Work.checked _ 0x6d4b59b344d9b3617333998da6c235b526ad68d6b435ada0da6b3610db1b4b59b311b35b520db6361b3669b1b363606cd8cda6d1866e67272d98366c6cd86c346d66cce4366c6b535a1b60ce6b358d86c0db16d61adb11b3986b6639b82db386b11d33a9d0da35ad3a1cb474cd35a7474c06cd8b971ae43666cc6ce16b636c708dac7472db06cd86b4d9b0b5b4e86cb67101cccd9c6c32d66c6cd36614dac65acd668a36a716b36668a6cd8b6a50e66731b3636636cd81d4d9a6cd3981b363366d1866ccdb18d8b666c6cd8da1936b1b16b36668c80
  decide +kernel

theorem part_llrlrrrlrrlrrllrrrlrrrlrrlrr : start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.l.r.r.r.l.r.r.r.l.r.r.l.r.r.ok :=
  Work.join start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.l.r.r.r.l.r.r.r.l.r.r.l.r.r (by decide +kernel) part_llrlrrrlrrlrrllrrrlrrrlrrlrrl part_llrlrrrlrrlrrllrrrlrrrlrrlrrr

theorem part_llrlrrrlrrlrrllrrrlrrrlrrlr : start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.l.r.r.r.l.r.r.r.l.r.r.l.r.ok :=
  Work.join start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.l.r.r.r.l.r.r.r.l.r.r.l.r (by decide +kernel) part_llrlrrrlrrlrrllrrrlrrrlrrlrl part_llrlrrrlrrlrrllrrrlrrrlrrlrr

theorem part_llrlrrrlrrlrrllrrrlrrrlrrl : start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.l.r.r.r.l.r.r.r.l.r.r.l.ok :=
  Work.join start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.l.r.r.r.l.r.r.r.l.r.r.l (by decide +kernel) part_llrlrrrlrrlrrllrrrlrrrlrrll part_llrlrrrlrrlrrllrrrlrrrlrrlr

theorem part_llrlrrrlrrlrrllrrrlrrrlrrrl : start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.l.r.r.r.l.r.r.r.l.r.r.r.l.ok := by
  apply Work.checked _ 0x1b368d99b66c0d9b1b3660e73361a6cd6d21d8d39b036b4b86d986b5b236d306cb69a4d6c8d9b16cd89acd636435b326b991ad935a5b480d96b3568c6cb5b186cb5ac4d96c86ccb56c9ad46365ad368c365acd68c6cb69039749b90d9ad1b363366cd81b36366cc1ad356a36717389b38b69c4366c6b4d5a81b35b588dc6d0d9b46cd83569ab51b362d9c4d69b45b4e21acd635a6ad406d3396cd88d6cd8b6c0d69cb46ccd6b20d6a6d1b2d39973886cd8d5a9ab5036c5acd63666c272d9b4e11b362d66cd84d5a6b51b367086cb6731396ce9c235b526cd8b66cc41ab4d5a8db2745d389ad93a2db2744366c6ab5355a806d8e8d69ad0e5b63b00
  decide +kernel

theorem part_llrlrrrlrrlrrllrrrlrrrlrrrrll : start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.l.r.r.r.l.r.r.r.l.r.r.r.r.l.l.ok := by
  apply Work.checked _ 0x6d63365ad35a0d99b2d8d6c8dac0d9b16c6cb46ccd9b16acd680d66b46b4da745b21acd8d69ccb640dd46c366c5ab66366c6cd826d8d8ba6d446ba635cc8e6d61359b346b9935a06ce70b5a6cd1b36366c1365ad8d9b1b608d9b16ad98d9b1b3609b2d8d6c8e9b5841ccb4e65a365ac6cb6169b2d8d96c2d0d5a9ab51ad93c8b64d6c9d916e2074e0
  decide +kernel

theorem part_llrlrrrlrrlrrllrrrlrrrlrrrrlr : start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.l.r.r.r.l.r.r.r.l.r.r.r.r.l.r.ok := by
  apply Work.checked _ 0x6cd8b66cd1359ac6d23669ad1b3626ce65b1ad9035b626cd8b6c46e4d6c6cd883996a738b991b36366c2d9b1b61366c66cd8d9b086b4d68db1c5d8e26ce2db1e103674e86cd8359b36173339c6366c6cd86cd826cd9b0b59b346ce70d9ce046d8b5a6cd8cd984d9c5d386b646d4d66cc21b52d66d8d1366cc5b3366366b61b308d7949b34b5a74ce61078e2b53b1c56a365b3626cb645ce26cb66c4d96d22e6d10d5a9aad46ce2b65366c6d85738a074e0
  decide +kernel

theorem part_llrlrrrlrrlrrllrrrlrrrlrrrrl : start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.l.r.r.r.l.r.r.r.l.r.r.r.r.l.ok :=
  Work.join start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.l.r.r.r.l.r.r.r.l.r.r.r.r.l (by decide +kernel) part_llrlrrrlrrlrrllrrrlrrrlrrrrll part_llrlrrrlrrlrrllrrrlrrrlrrrrlr

theorem part_llrlrrrlrrlrrllrrrlrrrlrrrrr : start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.l.r.r.r.l.r.r.r.l.r.r.r.r.r.ok := by
  apply Work.checked _ 0x6b4b64d9b362366cd89b59ab40d6c9b2e46cd8d39ad35a035a7385ccd8e66c36c7609b39c2d66cd1d8e11b3662d99ccc6cd8d984db16b35a366c6cd821b99b0ecd60d99cc6cd8d9c0d3696cd989b62d66cc73361036b58c7646b66c5b0db4c1b2db1e384d9b17348d6c6b646cda6d09b6366c4365ad8e49ad991b362da6d8e84d59ad1b620359ad19ce2e64e71732361b4b569ab46c1b2d5a6ad1365acd621ad35a339c5b2738b9918d996cb64d5a8c35a5b2d365a26cb5a6b440ec71ce1b0
  decide +kernel

theorem part_llrlrrrlrrlrrllrrrlrrrlrrrr : start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.l.r.r.r.l.r.r.r.l.r.r.r.r.ok :=
  Work.join start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.l.r.r.r.l.r.r.r.l.r.r.r.r (by decide +kernel) part_llrlrrrlrrlrrllrrrlrrrlrrrrl part_llrlrrrlrrlrrllrrrlrrrlrrrrr

theorem part_llrlrrrlrrlrrllrrrlrrrlrrr : start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.l.r.r.r.l.r.r.r.l.r.r.r.ok :=
  Work.join start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.l.r.r.r.l.r.r.r.l.r.r.r (by decide +kernel) part_llrlrrrlrrlrrllrrrlrrrlrrrl part_llrlrrrlrrlrrllrrrlrrrlrrrr

theorem part_llrlrrrlrrlrrllrrrlrrrlrr : start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.l.r.r.r.l.r.r.r.l.r.r.ok :=
  Work.join start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.l.r.r.r.l.r.r.r.l.r.r (by decide +kernel) part_llrlrrrlrrlrrllrrrlrrrlrrl part_llrlrrrlrrlrrllrrrlrrrlrrr

theorem part_llrlrrrlrrlrrllrrrlrrrlr : start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.l.r.r.r.l.r.r.r.l.r.ok :=
  Work.join start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.l.r.r.r.l.r.r.r.l.r (by decide +kernel) part_llrlrrrlrrlrrllrrrlrrrlrl part_llrlrrrlrrlrrllrrrlrrrlrr

theorem part_llrlrrrlrrlrrllrrrlrrrl : start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.l.r.r.r.l.r.r.r.l.ok :=
  Work.join start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.l.r.r.r.l.r.r.r.l (by decide +kernel) part_llrlrrrlrrlrrllrrrlrrrll part_llrlrrrlrrlrrllrrrlrrrlr

theorem part_llrlrrrlrrlrrllrrrlrrrrll : start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.l.r.r.r.l.r.r.r.r.l.l.ok := by
  apply Work.checked _ 0x1ad368da635a6b46b4da0d9b16b4d686ab66c435b531ad38e98d69ad1ad3a0356d3346b4e8e98d69ad1ad3a06d74cc0d69ad1ad3a5a1b8e6c370b5c9ad06e335a35ac39ad89c72e46e8cdc5b209ab5a36a35c9ad1d2cd68366c5ad35a1b362d9b1074b4da3698d69d2d1d2d3720d69ad1ad35a1cd362d69ad035b94c6b4e8e98d69ad1ad3a00d5b4cd196cd35a6730a6d6362dac51ad9b1356cd88dccc535a71b362d6b06cd886d38d36c5a6da46dac3839d82d69b46d31ad35a36969b41935b94c716cd35a71d30a395a6da8cce585b4cd3969b46d30c9b362d66b4356cd88d74cc640
  decide +kernel

theorem part_llrlrrrlrrlrrllrrrlrrrrlrll : start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.l.r.r.r.l.r.r.r.r.l.r.l.l.ok := by
  apply Work.checked _ 0x72e68d9b168d69ad1c6d4d9b10e9ad616b6639c472e6c472e6c8d66b46835a6b3586b4d66b03395b529ad46b5366c5a1b532d66ccd14e65b528d96d29ad41da36b4235b171ad1cb5b1c1ad6c4d968d66b471ad6c41ad9365b216b4d68d6c5a7343574a6b46b4d6c5a0d88d66b4674d6c4735b0f06b72359ad1a356b19cd5ad01ad4d9b0d5a9cb35816b4d6c5a35b169cd0e5ca6b46b4d5ac6836b4735a11ad6c63a356b471adb11ad6c60d96c9b2d982d69b46d31ad36968da5a6d06e10
  decide +kernel

theorem part_llrlrrrlrrlrrllrrrlrrrrlrlr : start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.l.r.r.r.l.r.r.r.r.l.r.l.r.ok := by
  apply Work.checked _ 0x6b62ce68e670d71ad8b46ad68ce6b620eb1b5a0b5a6b46b4da1ae535a35a6d8b41c8d6b1c6d2cd68d6d306c5ad363698d69ad1d2d368323671a6b58cdb48db4706d68d69ad05ad368da635a6b46d2d368391add263742e99a6b4da3a6190
  decide +kernel

theorem part_llrlrrrlrrlrrllrrrlrrrrlrl : start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.l.r.r.r.l.r.r.r.r.l.r.l.ok :=
  Work.join start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.l.r.r.r.l.r.r.r.r.l.r.l (by decide +kernel) part_llrlrrrlrrlrrllrrrlrrrrlrll part_llrlrrrlrrlrrllrrrlrrrrlrlr

theorem part_llrlrrrlrrlrrllrrrlrrrrlrrll : start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.l.r.r.r.l.r.r.r.r.l.r.r.l.l.ok := by
  apply Work.checked _ 0x1b4d99a6cd8d98356cb1ad366366c6cd80dd1cd6cd02dc5cd5b3426b90dac732d35c86dac1b36366c366c6cd816d3666c6cd8d9835ccc6cd8d9b0d9b1b36036d1d359b33408da9ad35a1b6a1e8c732d35a34da9ad35a0da6b35a1ba06cd8d9b0e5a6b46b4e604d69cb46ba4d686e2d3a6ad6685c8d69cb41ba339b16d22e71b139ab5a1e1b363366c616da8cd9b1c6d3820
  decide +kernel

theorem part_llrlrrrlrrlrrllrrrlrrrrlrrlr : start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.l.r.r.r.l.r.r.r.r.l.r.r.l.r.ok := by
  apply Work.checked _ 0x1aba668d731ad0e6ae65a0dae661c399731ae986ce626b635cc9ad9c41ae66369c6c6b69c0e6b9980e99d26cd1b8d3986b35b0e359b3613671b52369cda1b49cda3980e70d6a6b46e26b56366c46b58d6a6b436d581b68b6a6b36684d731ad991b88d9969ae4726b58d6a6b4073a2cd9636969ad0da6e45a6cd6a2d1b3365b0b936b16c818d6b58c6cd8d9b0e71b816e339b68709b6335a9ad991b54366c6cd86cd8d9b02da6cce9b41b86ae65a35a6b1ad366c0e6ad66811b5366c4dd0dd18d69ae64726d4d9b11b5359ad0dd03669b361cb3635a6c08
  decide +kernel

theorem part_llrlrrrlrrlrrllrrrlrrrrlrrl : start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.l.r.r.r.l.r.r.r.r.l.r.r.l.ok :=
  Work.join start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.l.r.r.r.l.r.r.r.r.l.r.r.l (by decide +kernel) part_llrlrrrlrrlrrllrrrlrrrrlrrll part_llrlrrrlrrlrrllrrrlrrrrlrrlr

theorem part_llrlrrrlrrlrrllrrrlrrrrlrrr : start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.l.r.r.r.l.r.r.r.r.l.r.r.r.ok := by
  apply Work.checked _ 0x6dac38d9b1c6b6382f1ce1b136a6b4d686da86cd8e6c366c73605cd6b0e366c6cd86cd8d9b02369ad89b878c6b35a34da6b623a6b35a1b81ad366c3569b3604d69ad1ad35a1cce670b5a72d078ccd639b6271ad1e335a08d726b46b4e9686e2e6d684d7235c9ad078ce5c8b5ac4e6ad6871b363366c616e8cd9b19b4c21acd68da8d749ad1d2cd68366c5ad35a1ad62d69ad00
  decide +kernel

theorem part_llrlrrrlrrlrrllrrrlrrrrlrr : start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.l.r.r.r.l.r.r.r.r.l.r.r.ok :=
  Work.join start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.l.r.r.r.l.r.r.r.r.l.r.r (by decide +kernel) part_llrlrrrlrrlrrllrrrlrrrrlrrl part_llrlrrrlrrlrrllrrrlrrrrlrrr

theorem part_llrlrrrlrrlrrllrrrlrrrrlr : start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.l.r.r.r.l.r.r.r.r.l.r.ok :=
  Work.join start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.l.r.r.r.l.r.r.r.r.l.r (by decide +kernel) part_llrlrrrlrrlrrllrrrlrrrrlrl part_llrlrrrlrrlrrllrrrlrrrrlrr

theorem part_llrlrrrlrrlrrllrrrlrrrrl : start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.l.r.r.r.l.r.r.r.r.l.ok :=
  Work.join start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.l.r.r.r.l.r.r.r.r.l (by decide +kernel) part_llrlrrrlrrlrrllrrrlrrrrll part_llrlrrrlrrlrrllrrrlrrrrlr

theorem part_llrlrrrlrrlrrllrrrlrrrrrll : start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.l.r.r.r.l.r.r.r.r.r.l.l.ok := by
  apply Work.checked _ 0x72d363698d69cb46d2d3683359a6cc6b4d68d69ac1359ab536866b4d66b08b699a6d2d368da6196b358d69ac6b4d0a6b698ad66b3614366c5a7364736c4f072e535b168d66b51a735b106b4d8b5a9ad0e6d8715ab6535a81b4ce5b4b86e435a69ac6b4d68d69b01b368cd9b4616b62d39a39a70d6a6b62d1ad8b4e6d88370b5a6b46b4da1ab94d68d69b62d064d6b1c6d2cd68d74b0716b34d635a6b472d360a0
  decide +kernel

theorem part_llrlrrrlrrlrrllrrrlrrrrrlr : start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.l.r.r.r.l.r.r.r.r.r.l.r.ok := by
  apply Work.checked _ 0x1b68ccd6c36cd61c6c6da335a0b9a71cc6b62d39a39ad89c1b84d9b16b4d68732d9b11acda668c8d9b16b4d68734d8b66c4732d4db49c5e3226ad68da8d69ad1ab5a0d9b16cd89aad9b1036d871d8c6d3a36d8706cd9b0d9ad066cd8b4d9a36a6cd89ba0d7326cb46cd8b9366cd88366b46cd68274ce63a674c2da71e31b2d36c8dad89e0736c11b6c3359ac39cc6c36b35a1c6cd86db0e39c6c6cd80b69ad89b878c6cd8b4da6b62369ad89b81ad35a35a6b41366c5ad35a1b358b5a6b41e32d4e6d89c678cd820
  decide +kernel

theorem part_llrlrrrlrrlrrllrrrlrrrrrl : start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.l.r.r.r.l.r.r.r.r.r.l.ok :=
  Work.join start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.l.r.r.r.l.r.r.r.r.r.l (by decide +kernel) part_llrlrrrlrrlrrllrrrlrrrrrll part_llrlrrrlrrlrrllrrrlrrrrrlr

theorem part_llrlrrrlrrlrrllrrrlrrrrrrlll : start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.l.r.r.r.l.r.r.r.r.r.r.l.l.l.ok := by
  apply Work.checked _ 0x6cd8b69c4da59ada46c8e666b98726d359ad40da6ccd585ab998e7426cd8b6a6c46cd8ba6d13699ad8b686cd88369b3359b07686b91732da94d7286ae663731b67039ab66839c5cd88b5b3197333671a29ccb6b140da66b35a3686e91b5335b50da3716b4d7320da6732cd6a3a06b94db168d6c5a74d0e95ad98a6b9472e535b1680d5a96e2b71626ae52e7167362c45b3626b4adc5b899397265cd8b9b13622d9b10
  decide +kernel

theorem part_llrlrrrlrrlrrllrrrlrrrrrrllr : start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.l.r.r.r.l.r.r.r.r.r.r.l.l.r.ok := by
  apply Work.checked _ 0x1ab998dc6da0ba666d3a39864e9b85ae663239b616b58e26b62da35ad88e64399a733a1b35a366c16cda398d9b1b360e709ae6369b0ba669b4e8e61b11ae98d6672d0b999b38e1ce13a6b616b998d883666ccd86d8d86d366cd06b916d4d9a6d60db5835b226cd8e6366c6ce0d66c3573346b3635ac0dc5ce22d99b38c6d98d874d99acd81ce2d9b110d749ad1aea61cad9b11aea6335a9ad1b56074dc2d746b6c435d331973235b1746b5b11ae98738b5a9ad01b52b6c535728d5b4a6b435b31b34d6c1b6c1ad16d62b59b345356d280d696ad49ad2b95ca47361b2b5a53655b2d93239b04
  decide +kernel

theorem part_llrlrrrlrrlrrllrrrlrrrrrrll : start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.l.r.r.r.l.r.r.r.r.r.r.l.l.ok :=
  Work.join start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.l.r.r.r.l.r.r.r.r.r.r.l.l (by decide +kernel) part_llrlrrrlrrlrrllrrrlrrrrrrlll part_llrlrrrlrrlrrllrrrlrrrrrrllr

theorem part_llrlrrrlrrlrrllrrrlrrrrrrlr : start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.l.r.r.r.l.r.r.r.r.r.r.l.r.ok := by
  apply Work.checked _ 0x6cba5366c5a35a6b469b4d9b10da9c5ab699a29b2da946e2da64d66ba46a0da6d8715cad94d6a1ab668d66b439b60d8b69b368786b443699b62e1ba46b4d68da35b623a66b35a3a06b4d68d69b0e5729ad46b535a0369b645a6d36a2d0d5ad469cd5ad07356b4386cd8b99356b468d5ad1a7356b406ae535a35a6d8b436a56b6629aba51aba535a074ce5ab5a31d0d69b1b4c6b4e5a36c5a6d01ad69365ab522e4db29ab5a51720
  decide +kernel

theorem part_llrlrrrlrrlrrllrrrlrrrrrrl : start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.l.r.r.r.l.r.r.r.r.r.r.l.ok :=
  Work.join start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.l.r.r.r.l.r.r.r.r.r.r.l (by decide +kernel) part_llrlrrrlrrlrrllrrrlrrrrrrll part_llrlrrrlrrlrrllrrrlrrrrrrlr

theorem part_llrlrrrlrrlrrllrrrlrrrrrrrlll : start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.l.r.r.r.l.r.r.r.r.r.r.r.l.l.l.ok := by
  apply Work.checked _ 0x1b335a9ad1b560d6e6630d9ac66cb69b11b335cc6b991b580d66b1acd61acd68d66cb40cda6c5b26d58d9b11b56366c4db50738b6a6b6684da6c5b235a9ad991b26d6366c41ab53966b0d66b1b8b365818
  decide +kernel

theorem part_llrlrrrlrrlrrllrrrlrrrrrrrllr : start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.l.r.r.r.l.r.r.r.r.r.r.r.l.l.r.ok := by
  apply Work.checked _ 0x6cb635b23a6b6135b1ae64d68359b346b698d6873574cd0366c5b4d6c6b609acd68e6c46cd8d96c3673136c6ba635cc80db1d16e26cb711b34d9b0cd9a6cd6136c66d621d38b99365cc8d9b1ad866cd8d9b09b363366c6cd840d726b43a6d616b58d9a6b4d609b98d8b9c46b9935a39b44d5b4cd1b3621ab6636731b360b999b38e61ad366c35a6cd813a6b585ae66359b1acd608e6b516d63669b363609ae98d6ce239b441b2cd9636b46d6a169b4dac2d0d959b2b1ada4d6b48b4d6b49b2d6916818
  decide +kernel

theorem part_llrlrrrlrrlrrllrrrlrrrrrrrll : start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.l.r.r.r.l.r.r.r.r.r.r.r.l.l.ok :=
  Work.join start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.l.r.r.r.l.r.r.r.r.r.r.r.l.l (by decide +kernel) part_llrlrrrlrrlrrllrrrlrrrrrrrlll part_llrlrrrlrrlrrllrrrlrrrrrrrllr

theorem part_llrlrrrlrrlrrllrrrlrrrrrrrlr : start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.l.r.r.r.l.r.r.r.r.r.r.r.l.r.ok := by
  apply Work.checked _ 0x72d9b384d9ac6c8d5a6b51b3626cd6c9ad0396ce9c26cd8b6c46cd8b66cd84d9ac6c8359ac7638b9939c5cc86cd8d5a6ad035b1b60d9ac6cd8db05d334e99d30d9b1b3609b362d5b34736c11b4d66cd0b574cd1ad358d9ad04dcc6c5d36c21b358db1d82e99cc74e39873636c13674e16cd366c36c7608d9ac6cd8d9b05ccd399cc366cd86cd6c09b39c2d5b346cd8d9b041ab35637166e2c366c6ab3656818da66b66c472d6a6b46c1b362e365a36672d66b406cd8d66b4366b3607386d8b6b1c4d9b16c8dcc6c5ce26b568d9b10e6c5ad3668e709cb6691b62d6cc6d36c1369b1738835a6b3586b4d66b030
  decide +kernel

theorem part_llrlrrrlrrlrrllrrrlrrrrrrrl : start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.l.r.r.r.l.r.r.r.r.r.r.r.l.ok :=
  Work.join start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.l.r.r.r.l.r.r.r.r.r.r.r.l (by decide +kernel) part_llrlrrrlrrlrrllrrrlrrrrrrrll part_llrlrrrlrrlrrllrrrlrrrrrrrlr

theorem part_llrlrrrlrrlrrllrrrlrrrrrrrr : start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.l.r.r.r.l.r.r.r.r.r.r.r.r.ok := by
  apply Work.checked _ 0x1b4d8b9c4da6cd88d5b346b535a1cd72b0396cda7426cd8b646cb635b239b1366b535a0359ac6e8b4e5a1acd63a7169b2d03a7439c5b5326cd8b51b362d935ab1a1ad63669b360b999b4e361b139c5b53239c5b53709b4d8b641ad35a35a6ad413666b4d68da1b6a61b63396cd88d99ad35a3681b3366c3666b36066cd8b4da68da9a6e8365ca6cd8b46cd8b4da6cd8836b46cd68235ccc6b4d686dac1b6a31ccb98d73237135b1ad4d6835ccc6b4d686daa06b36366c36c5a72d1cb936066cd8b4da9a36a9b3626da837174dc26d362e46b535a3936a9b3620d69ab46b4d66b026b698d9b13a6ccc3699acd68e86cd8d9b0d86b698d9b1ad86c0b9a7878c6b62d39ad88e6b62781b5a35a6b410
  decide +kernel

theorem part_llrlrrrlrrlrrllrrrlrrrrrrr : start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.l.r.r.r.l.r.r.r.r.r.r.r.ok :=
  Work.join start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.l.r.r.r.l.r.r.r.r.r.r.r (by decide +kernel) part_llrlrrrlrrlrrllrrrlrrrrrrrl part_llrlrrrlrrlrrllrrrlrrrrrrrr

theorem part_llrlrrrlrrlrrllrrrlrrrrrr : start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.l.r.r.r.l.r.r.r.r.r.r.ok :=
  Work.join start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.l.r.r.r.l.r.r.r.r.r.r (by decide +kernel) part_llrlrrrlrrlrrllrrrlrrrrrrl part_llrlrrrlrrlrrllrrrlrrrrrrr

theorem part_llrlrrrlrrlrrllrrrlrrrrr : start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.l.r.r.r.l.r.r.r.r.r.ok :=
  Work.join start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.l.r.r.r.l.r.r.r.r.r (by decide +kernel) part_llrlrrrlrrlrrllrrrlrrrrrl part_llrlrrrlrrlrrllrrrlrrrrrr

theorem part_llrlrrrlrrlrrllrrrlrrrr : start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.l.r.r.r.l.r.r.r.r.ok :=
  Work.join start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.l.r.r.r.l.r.r.r.r (by decide +kernel) part_llrlrrrlrrlrrllrrrlrrrrl part_llrlrrrlrrlrrllrrrlrrrrr

theorem part_llrlrrrlrrlrrllrrrlrrr : start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.l.r.r.r.l.r.r.r.ok :=
  Work.join start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.l.r.r.r.l.r.r.r (by decide +kernel) part_llrlrrrlrrlrrllrrrlrrrl part_llrlrrrlrrlrrllrrrlrrrr

theorem part_llrlrrrlrrlrrllrrrlrr : start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.l.r.r.r.l.r.r.ok :=
  Work.join start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.l.r.r.r.l.r.r (by decide +kernel) part_llrlrrrlrrlrrllrrrlrrl part_llrlrrrlrrlrrllrrrlrrr

theorem part_llrlrrrlrrlrrllrrrlr : start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.l.r.r.r.l.r.ok :=
  Work.join start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.l.r.r.r.l.r (by decide +kernel) part_llrlrrrlrrlrrllrrrlrl part_llrlrrrlrrlrrllrrrlrr

theorem part_llrlrrrlrrlrrllrrrl : start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.l.r.r.r.l.ok :=
  Work.join start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.l.r.r.r.l (by decide +kernel) part_llrlrrrlrrlrrllrrrll part_llrlrrrlrrlrrllrrrlr

theorem part_llrlrrrlrrlrrllrrrrll : start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.l.r.r.r.r.l.l.ok := by
  apply Work.checked _ 0x6
  decide +kernel

theorem part_llrlrrrlrrlrrllrrrrlrl : start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.l.r.r.r.r.l.r.l.ok := by
  apply Work.checked _ 0x74d5a8d6a6ae50
  decide +kernel
