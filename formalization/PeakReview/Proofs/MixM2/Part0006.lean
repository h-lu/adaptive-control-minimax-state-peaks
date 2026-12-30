module

public import PeakReview.Proofs.MixM2.Part0005

/-! Mixed root 2, leaves 105109 through 122635 of the proposed subdivision.
The unsigned trace checks both children even if an earlier guard could have closed their parent. -/

@[expose] public section

namespace StatePeaks.Proof.Mesh.Fast.M2

set_option maxHeartbeats 40000000
set_option maxRecDepth 32768

theorem part_lllllllrlrrrlrrll : start.l.l.l.l.l.l.l.r.l.r.r.r.l.r.r.l.l.ok := by
  apply Work.checked _ 0x1e8da6b630dad1b35a1cc36e4736c236cd86b366c6c1b5a35b0dc70736c8e6c4399cc78e3b4781d8dd30ec6d606cd8d9a734d8359ac6ad356836d1c1ad399ce0e746e0d9b1b3586b4d6b0721ce39c39ce46e86da3c73839cd039c793878d93a35cc6c9cc1acd668e569a9b8e3934e560366c78cd3586b353569ab41ad3568db40d9cc78e371c1ad8d9b0da6ad606cd359a366ad08366cd87361b31b4d89b6362d991ab66c35ad0ed1c3664db46c69a86b3668d9a72cd8369b35839d1b0d9ad1b1a35a6cd61b61cc6d8d88d9a6ccd1b334e58da6cc6c734c1b358d69b2d06b58d66acd0e6d606cd68d8e46ad63669cb34366b50db46c369c40
  decide +kernel

theorem part_lllllllrlrrrlrrlr : start.l.l.l.l.l.l.l.r.l.r.r.r.l.r.r.l.r.ok := by
  apply Work.checked _ 0x6d9a3b31b660db1d36836c74d86ce70366c7366c1b34e6cd81ad35b360d9b6606d8d8e71cc6cd8d835b1b33666836c6c73363669b306b6c3666ccd0366d1b398d9b41b6366cc1ce366c6cd836c6b6600
  decide +kernel

theorem part_lllllllrlrrrlrrl : start.l.l.l.l.l.l.l.r.l.r.r.r.l.r.r.l.ok :=
  Work.join start.l.l.l.l.l.l.l.r.l.r.r.r.l.r.r.l (by decide +kernel) part_lllllllrlrrrlrrll part_lllllllrlrrrlrrlr

theorem part_lllllllrlrrrlrrr : start.l.l.l.l.l.l.l.r.l.r.r.r.l.r.r.r.ok := by
  apply Work.checked _ 0x1adccd731c1d7303b98786dc356e63686d9b0369ba70e0399ec1e474dcc36738738e71b81b66359b38d80f46d39c7383a6d601e63ad1b58733b878730ed87b073a370e6c738039d3a3a9e339680d678f0db61ec06d8f0db86e0e67c3c399a1b8e39b706db06d8d8dc7006b678f039c6e386ce668e678f0d99a01d8d68e71b31e38f18e71e1e30359a7334d9a1b38d34d636c6e1cd8738e46e38e4e580e71acd66cd06cd68d59cb34d400
  decide +kernel

theorem part_lllllllrlrrrlrr : start.l.l.l.l.l.l.l.r.l.r.r.r.l.r.r.ok :=
  Work.join start.l.l.l.l.l.l.l.r.l.r.r.r.l.r.r (by decide +kernel) part_lllllllrlrrrlrrl part_lllllllrlrrrlrrr

theorem part_lllllllrlrrrlr : start.l.l.l.l.l.l.l.r.l.r.r.r.l.r.ok :=
  Work.join start.l.l.l.l.l.l.l.r.l.r.r.r.l.r (by decide +kernel) part_lllllllrlrrrlrl part_lllllllrlrrrlrr

theorem part_lllllllrlrrrl : start.l.l.l.l.l.l.l.r.l.r.r.r.l.ok :=
  Work.join start.l.l.l.l.l.l.l.r.l.r.r.r.l (by decide +kernel) part_lllllllrlrrrll part_lllllllrlrrrlr

theorem part_lllllllrlrrrr : start.l.l.l.l.l.l.l.r.l.r.r.r.r.ok := by
  apply Work.checked _ 0x1d3cc3dc3c1adc9d03e1c6c7c36c4f88f1c9b41cb935a35639b87386e361ce2d1e36398e5603c74f306b4e99b0e669cccd35980ec66b9a70e86ad668d5b34c1ae98ea740
  decide +kernel

theorem part_lllllllrlrrr : start.l.l.l.l.l.l.l.r.l.r.r.r.ok :=
  Work.join start.l.l.l.l.l.l.l.r.l.r.r.r (by decide +kernel) part_lllllllrlrrrl part_lllllllrlrrrr

theorem part_lllllllrlrr : start.l.l.l.l.l.l.l.r.l.r.r.ok :=
  Work.join start.l.l.l.l.l.l.l.r.l.r.r (by decide +kernel) part_lllllllrlrrl part_lllllllrlrrr

theorem part_lllllllrlr : start.l.l.l.l.l.l.l.r.l.r.ok :=
  Work.join start.l.l.l.l.l.l.l.r.l.r (by decide +kernel) part_lllllllrlrl part_lllllllrlrr

theorem part_lllllllrl : start.l.l.l.l.l.l.l.r.l.ok :=
  Work.join start.l.l.l.l.l.l.l.r.l (by decide +kernel) part_lllllllrll part_lllllllrlr

theorem part_lllllllrrll : start.l.l.l.l.l.l.l.r.r.l.l.ok := by
  apply Work.checked _ 0x1cad4f1c6c4d6c5b9c39c39c62365b2cd86ae65b26c13a6b591d4ea2355b349aad9a474e2788d74e1d389b353639c74c9c8eba31e61ad98d369b19ac8366c6b4759a681cd4d9a74cd46ce81adce1e1bc30ec71b1b36b0e71b239b478e40d669ad8d74c70dce0ea738635a9ab45a686b34d731acd86e4d1b32cc0ea6ae668754ea81cb9c62da64d9b26c5b3235a6ad0d69ad1359a5b2cd949b2cd2d966a9160e726c6cd9b0e6cc1cf0d4d8d9b06cc6ad69a3a26b64d6a2ea646adc59a3596b34d50b53a9d451cd8d93668e6cd473660e99b1d96a0d675869ad66360d5b31aba1acce70366696c9acb51cc6b3626acad599355aa2c0
  decide +kernel

theorem part_lllllllrrlr : start.l.l.l.l.l.l.l.r.r.l.r.ok := by
  apply Work.checked _ 0x7d0bc79c672e7346e06e4da07a836d1f48d6b1b33c69cb91ac1cc1ea1ec2fb10e66e3c1d8db0e70f4da39c03c9cb70365a6cb1ad5936716b34c8d6a6ad410
  decide +kernel

theorem part_lllllllrrl : start.l.l.l.l.l.l.l.r.r.l.ok :=
  Work.join start.l.l.l.l.l.l.l.r.r.l (by decide +kernel) part_lllllllrrll part_lllllllrrlr

theorem part_lllllllrrrll : start.l.l.l.l.l.l.l.r.r.r.l.l.ok := by
  apply Work.checked _ 0x1cd8d9b1b61b0e6c6d8db0d8365b26ce6c1b2d98d9cd80db31cd986cc6d98e6cc3661d8cec60d9966ac6ab3561b36366c0d99ad35a1b6136c74ec361b637186b6636738369b39c06d98e6cc36636c6d86cc3b19d306ad3568d9b06cb5a6b0dac2365c9b1b4d8e6369b1b0d5b21b58b6b135a3699ccc72b941accd98d6874c9ad34d9b1b1ce386b436c5b89a733396395ca0d698e990da7331b639c68759a36b4d60733a63ab506b4e34e74686d8e71b0e6c6cc39ad35a1cd69ac0da674c7666cc0d5a9d6a1a6ce6c3606cd34d9a6b0e35b1c355ac99cc35663669ac6b4d466cd31acb52d91ab4e0d966b16cb3589b32d9466cd2d9a4d95b28d1ab54cb6a645ab362d993562d9b16cc9cad4635665ab53220
  decide +kernel

theorem part_lllllllrrrlrll : start.l.l.l.l.l.l.l.r.r.r.l.r.l.l.ok := by
  apply Work.checked _ 0x6d8dad0db1ad1b6356b035ac36cc73661b60db1b3363586d68d99b1b306b61b366c36c0da6c5b89b32d90dad1da1b635a6b0e6d41d1cd9b0e6cd83a1b5a3666c6cc36c6cd360cd9b1b61c1b32d693656c8367386d1b39c35a1b6366c36371ad86c1ab3561b3634d9b1b0d9b1b361b1b36366c360d5a732d41b636366c358db1a6b46a399a6b45ab4d688d6366c66cd8d86b4d68b5a6b446cd06ad4e1cd8d8f18e6d869b88d4d9b1b1cd8d1b34d68d8d9b461ad0e69ac69b3626b4da2e6466cd8d366c635a6b45b388d0ea60
  decide +kernel

theorem part_lllllllrrrlrlr : start.l.l.l.l.l.l.l.r.r.r.l.r.l.r.ok := by
  apply Work.checked _ 0x1b3639c4d9b3586cb9b1b075a6b4d6981ae668d740d9d3a1d3a27336399ca36c6d869d8db0e990fc61ad635b30d9b1b1ad3636980e66c73361d669b3340371b1b370da7360763b0dc6d8371b4e1b6c39b1b601ce37138d66d89d0d9b271b693a0738cdb361b71b60739d0e73a03cc7986e361b36cc39b1b3660d9b661ce39c680e7469ce31b1b679c3c0f48d6a72d19ab64d96a26ce2da710732d93636bc6351b362d9b1356a00
  decide +kernel

theorem part_lllllllrrrlrl : start.l.l.l.l.l.l.l.r.r.r.l.r.l.ok :=
  Work.join start.l.l.l.l.l.l.l.r.r.r.l.r.l (by decide +kernel) part_lllllllrrrlrll part_lllllllrrrlrlr

theorem part_lllllllrrrlrr : start.l.l.l.l.l.l.l.r.r.r.l.r.r.ok := by
  apply Work.checked _ 0x739c2ee136c6e19e388e6d87366c1b636c3c73a06b58366c6cd873639b06e35ad0e70d9b61b81b46cd66c366b360d9ce1b4d86cdc3a6c0d6c0d66c6d8b9b1a365b21b3639c5ce26ad413c5a6cb4739b0ee0e6e86e0c78e6c39c371c730ce6b361cd9b07363a6c371ce0706cd8e71b26e346ac366738b9c4d608f166a6ad1ce6c370db1b839b46788d9a1b38b9c4d68d35b1ad987386e35b30e70738ce711b306b66c36cc26b4d63c719ac6396697368d8dc639630db31d910
  decide +kernel

theorem part_lllllllrrrlr : start.l.l.l.l.l.l.l.r.r.r.l.r.ok :=
  Work.join start.l.l.l.l.l.l.l.r.r.r.l.r (by decide +kernel) part_lllllllrrrlrl part_lllllllrrrlrr

theorem part_lllllllrrrl : start.l.l.l.l.l.l.l.r.r.r.l.ok :=
  Work.join start.l.l.l.l.l.l.l.r.r.r.l (by decide +kernel) part_lllllllrrrll part_lllllllrrrlr

theorem part_lllllllrrrrlll : start.l.l.l.l.l.l.l.r.r.r.r.l.l.l.ok := by
  apply Work.checked _ 0x7ac3ad0e70e7668738395b28d7a366d1b3836e36078dac6cd8d9b1ad80e6e746e01e6339b58dac1cd9ac6d83875a366cb9035acd35a6a36b1b365a01ce3b0e70e9e1ce0d9c6c738d8359b346cd986b358d6c1ad98d6cc366b1b40d5b334c35b1ccd86b4e66c1b8d8db0d99b0d9a6cc6b360d9a6b61acd86ccd66356c81ab6669a8399ac6cd86cd8d9b06d3596c8e6c366cb47360761acd4d9a6cd0d99a9aa6b35635983b01e2ed9c1b0eec1c6ec360da6cd86d9b06d6368d69b439c6d381c9cd6c36b4366c6c6cb64d9686cd8d5a6b0391b5366c36cc36b46c730d35ac746cd8d6636668680
  decide +kernel

theorem part_lllllllrrrrllr : start.l.l.l.l.l.l.l.r.r.r.r.l.l.r.ok := by
  apply Work.checked _ 0x1f38e70e71ce03f1c738733980f9c6e1b381bce39c39c6c039c7c678c78cf47803c7873b0e7607ad360f43d9b1ad07683d33cc6d00f99a1ee36366078f581ce3ccf1c399ce01e3c39d86ec0ed99b07687ac3b41dcc6d1b636c00
  decide +kernel

theorem part_lllllllrrrrll : start.l.l.l.l.l.l.l.r.r.r.r.l.l.ok :=
  Work.join start.l.l.l.l.l.l.l.r.r.r.r.l.l (by decide +kernel) part_lllllllrrrrlll part_lllllllrrrrllr

theorem part_lllllllrrrrlrll : start.l.l.l.l.l.l.l.r.r.r.r.l.r.l.l.ok := by
  apply Work.checked _ 0x74e78de6119cbc5da70799b31b4da07878d79840e66c73b1d83ce839b1c1e9ad60dacd9ac0f876b036b59a86da878f039da1cdb06b9c1d9a6d360ec36cd6870eb6619b6c206b6356c3a740
  decide +kernel

theorem part_lllllllrrrrlrlrl : start.l.l.l.l.l.l.l.r.r.r.r.l.r.l.r.l.ok := by
  apply Work.checked _ 0x79c3c39c6c36c6d8db21b366d073639c371ce039b4d8e5c9ad0d9ce2e7106cd66c6ad1ad356a0799b31b365a0e6b36359ab406cf169ad1ab47638bc713c59ca0db2d9839acd8e65a6ad06d6cc0736cd8d9b039b3666b039b5a6c1cd9b3603cce4e672399a733606cd9ac6cd81b66b43b06e6726cd1b36366c0dad360dad35a1d8037266cd34e1d33670e8d99a9ad06ccdc668d673340
  decide +kernel

theorem part_lllllllrrrrlrlrr : start.l.l.l.l.l.l.l.r.r.r.r.l.r.l.r.r.ok := by
  apply Work.checked _ 0x1f0b7b41e0f475e2e1cb71681d7907978b473b0f83b476878f40e4378f0e70f1e1b0ed17689cbc476c2ed84f17881b703cb78b41d9a6d38e5a6c0f01e537b1cc0f71c0ed363678e19ccecc386d8b5d10f1c6cec3b360e9d0dc7686c0736731ad1b4ecc38eb618e7619db08763c3b1c763a1d8e3601d68db63681e2eb91e83b8dc6720db3639726b439c738ce7180f9c00
  decide +kernel

theorem part_lllllllrrrrlrlr : start.l.l.l.l.l.l.l.r.r.r.r.l.r.l.r.ok :=
  Work.join start.l.l.l.l.l.l.l.r.r.r.r.l.r.l.r (by decide +kernel) part_lllllllrrrrlrlrl part_lllllllrrrrlrlrr

theorem part_lllllllrrrrlrl : start.l.l.l.l.l.l.l.r.r.r.r.l.r.l.ok :=
  Work.join start.l.l.l.l.l.l.l.r.r.r.r.l.r.l (by decide +kernel) part_lllllllrrrrlrll part_lllllllrrrrlrlr

theorem part_lllllllrrrrlrr : start.l.l.l.l.l.l.l.r.r.r.r.l.r.r.ok := by
  apply Work.checked _ 0x7535b69b0e6e0739b3635a0ddb301ea33b3361d66c1cd874e8da0edad3607b3600e5ae5c31e723ad0f6860
  decide +kernel

theorem part_lllllllrrrrlr : start.l.l.l.l.l.l.l.r.r.r.r.l.r.ok :=
  Work.join start.l.l.l.l.l.l.l.r.r.r.r.l.r (by decide +kernel) part_lllllllrrrrlrl part_lllllllrrrrlrr

theorem part_lllllllrrrrl : start.l.l.l.l.l.l.l.r.r.r.r.l.ok :=
  Work.join start.l.l.l.l.l.l.l.r.r.r.r.l (by decide +kernel) part_lllllllrrrrll part_lllllllrrrrlr

theorem part_lllllllrrrrr : start.l.l.l.l.l.l.l.r.r.r.r.r.ok := by
  apply Work.checked _ 0x1f42fd1db03ce03378bb870ee1e1dc6b643b680ecda1f073713a1e8dc6b6686cc3b635b20db1b4da1d1ce70c075d1cb58fa1e1e2d00dc9ec3c3ce06d478bd8f1c1da0dce71ce079b39c06d9b0db61b3366c6c0dac768d66ce3601cdd9839bb20db1b361b8dc371e0ec6cd8d9b01cd9b0dc6c78f076366c6cd801e74e83ce0f478d9a6cd839879b3610f38e61ce61ec79836c6b61ad636b06e30fa1cda369d0d03b1b38d8738d874d6b0d9b4366c6c4dd1b1b3887399a399b0d9ad1ad686d8dac1b363631d8ec39c39c6c403a76cd0f0e736b06db037a1b366c3671ce1d8d9b1b3806f0f31ad8e6cd80397c4e1cbb3627641b32d9a98d65ce363664c00
  decide +kernel

theorem part_lllllllrrrr : start.l.l.l.l.l.l.l.r.r.r.r.ok :=
  Work.join start.l.l.l.l.l.l.l.r.r.r.r (by decide +kernel) part_lllllllrrrrl part_lllllllrrrrr

theorem part_lllllllrrr : start.l.l.l.l.l.l.l.r.r.r.ok :=
  Work.join start.l.l.l.l.l.l.l.r.r.r (by decide +kernel) part_lllllllrrrl part_lllllllrrrr

theorem part_lllllllrr : start.l.l.l.l.l.l.l.r.r.ok :=
  Work.join start.l.l.l.l.l.l.l.r.r (by decide +kernel) part_lllllllrrl part_lllllllrrr

theorem part_lllllllr : start.l.l.l.l.l.l.l.r.ok :=
  Work.join start.l.l.l.l.l.l.l.r (by decide +kernel) part_lllllllrl part_lllllllrr

theorem part_lllllll : start.l.l.l.l.l.l.l.ok :=
  Work.join start.l.l.l.l.l.l.l (by decide +kernel) part_llllllll part_lllllllr

theorem part_llllllrllll : start.l.l.l.l.l.l.r.l.l.l.l.ok := by
  apply Work.checked _ 0x1d68acec558eb46b34db1a727330755ad21e89e89aad36955aa8a9ab4d56a39c69ccc6d2b51b8f0d8d4d5a83b4b50ec4e6aaf515913a950
  decide +kernel

theorem part_llllllrlllrlll : start.l.l.l.l.l.l.r.l.l.l.r.l.l.l.ok := by
  apply Work.checked _ 0x1f43743a9ad46b5359ab03738393669cba7458d1ad34e5d3a2c686ae535728d6a6b541ba366c1a35b391f18dc78c1ab53c65cc8e66a6ad1b34d98d66a0736a366c1d4d6a89ad34d974e8cd1a35b1a6cba74668d0d5ca6ae51ad5356a83a6b51b360d0d5a6b3519b526b1a6d4da8b4d4d1accd4d99a6a36a355ab44d6a58d8d6a6b5172729a0d746b36b06d35686b4d5ad0c6ad4d5a8b91ad35668d9a6acd0d8ea93a51ce36366b0dd8f0d8738d397260d669a9accd35a0e65ad1b64d96a86ad583665a9d2e9334d6466ab556a2359a72b346ccd8d966686b561ab35a6a26ad52c1aba9568366b0
  decide +kernel

theorem part_llllllrlllrllrl : start.l.l.l.l.l.l.r.l.l.l.r.l.l.r.l.ok := by
  apply Work.checked _ 0x1f28e6dc3e91ced3504f3a20d7a2cd4c78cd4ce5b669c6a1bab073accc3d06c74e8cd20
  decide +kernel

theorem part_llllllrlllrllrrl : start.l.l.l.l.l.l.r.l.l.l.r.l.l.r.r.l.ok := by
  apply Work.checked _ 0x1e8de38e63e31c74c1d356a0e7a8c36adc1b61ccf339c6c6e26a1cd99ce34d936581cda39b41ce8dd0d680d6a6dc34e4d5b4a0
  decide +kernel

theorem part_llllllrlllrllrrrl : start.l.l.l.l.l.l.r.l.l.l.r.l.l.r.r.r.l.ok := by
  apply Work.checked _ 0x6b58f0e98e66359e6686b559a366acd06ea39c1ba3a6d0d1acdab34369b43d18f4660d9b347336b07359b341b6367436d41b4d5acd0ed1d0db51a1e63a37669a0ea6b5ac0e5e1e0da6ccd359a1b636669ab41b536a1cd68e6b4361ab59a68d66b34d0da6d43a9b5180
  decide +kernel

theorem part_llllllrlllrllrrrr : start.l.l.l.l.l.l.r.l.l.l.r.l.l.r.r.r.r.ok := by
  apply Work.checked _ 0x1e5cd8e0df07e38c38ed9875a078e63b87b1c0db3646d9b1a1d93aa1b66a36ccd0ec9d403ae661fc1c3d66cc3969ad07c6c1db23cc1db33661b35a0f59ac360f4b6479a0359e63a1d94e8e63a9d1d300e7a4e5e3ad0f072e41e8df83c31ce2e7446ae9c70d6a03cdc39e06d9c6cec07790dad6b4073e0f878f06ed8e71b00e7d81cccf6603d8dce11b6c6e7086d98d9b1ccd86b98e71a36836b1b363668db1ce31b4073c738761da3b43b4760f47a1ce0ea751ce1d3a8c0ec78e39c3c6c3b1c738763c398753a8e63a9d180db1b334d969a1b4d99a6cb4d40794ed28d5ce4cd1ab9b319a0e78d68d8cda474e6c6b4738c71b486ad568d66b33400
  decide +kernel

theorem part_llllllrlllrllrrr : start.l.l.l.l.l.l.r.l.l.l.r.l.l.r.r.r.ok :=
  Work.join start.l.l.l.l.l.l.r.l.l.l.r.l.l.r.r.r (by decide +kernel) part_llllllrlllrllrrrl part_llllllrlllrllrrrr

theorem part_llllllrlllrllrr : start.l.l.l.l.l.l.r.l.l.l.r.l.l.r.r.ok :=
  Work.join start.l.l.l.l.l.l.r.l.l.l.r.l.l.r.r (by decide +kernel) part_llllllrlllrllrrl part_llllllrlllrllrrr

theorem part_llllllrlllrllr : start.l.l.l.l.l.l.r.l.l.l.r.l.l.r.ok :=
  Work.join start.l.l.l.l.l.l.r.l.l.l.r.l.l.r (by decide +kernel) part_llllllrlllrllrl part_llllllrlllrllrr

theorem part_llllllrlllrll : start.l.l.l.l.l.l.r.l.l.l.r.l.l.ok :=
  Work.join start.l.l.l.l.l.l.r.l.l.l.r.l.l (by decide +kernel) part_llllllrlllrlll part_llllllrlllrllr

theorem part_llllllrlllrlr : start.l.l.l.l.l.l.r.l.l.l.r.l.r.ok := by
  apply Work.checked _ 0x1ee88e37274de2733c6d1c1ad07c83a6e1cc6c6ec3c3c4d6cc6ccd9a7306b6c356b41d3666b343d187a8f139a073336a63749d4a6a758b5a94d0366ad99ad0dd136a61d36a335ce361b33666ccd41ad98d6a1b4d36668dc71a6f1334355ab50d5a9ab3956106bb5a8e4c3a83aea84
  decide +kernel

theorem part_llllllrlllrl : start.l.l.l.l.l.l.r.l.l.l.r.l.ok :=
  Work.join start.l.l.l.l.l.l.r.l.l.l.r.l (by decide +kernel) part_llllllrlllrll part_llllllrlllrlr

theorem part_llllllrlllrr : start.l.l.l.l.l.l.r.l.l.l.r.r.ok := by
  apply Work.checked _ 0x1e4d6cc6ccd9a68369aea587a0f0f93e286d978ce3643a6b5641e1b746da0e3e17dc31c1f0eb470e35cd3718dc74e1c8de2d035c9ae41f5838d8fb3607e07c3c0dcd394c6cd9a6e8a6b039669ae666a6a86b4da06b97238f45e881bc4b9d24e746cd899ada35b1306b34e9b54669a39b4669b1b56372b4d50da6d0dd137453745a6a0d5a6b3506aea539c69abcb4356b50e63439569ad3568cb53a543b11e8f508
  decide +kernel

theorem part_llllllrlllr : start.l.l.l.l.l.l.r.l.l.l.r.ok :=
  Work.join start.l.l.l.l.l.l.r.l.l.l.r (by decide +kernel) part_llllllrlllrl part_llllllrlllrr

theorem part_llllllrlll : start.l.l.l.l.l.l.r.l.l.l.ok :=
  Work.join start.l.l.l.l.l.l.r.l.l.l (by decide +kernel) part_llllllrllll part_llllllrlllr

theorem part_llllllrllrllll : start.l.l.l.l.l.l.r.l.l.r.l.l.l.l.ok := by
  apply Work.checked _ 0x6b4d68cd5a6ad18d67468b5a6b45ad35a26c4d66ad35a31ad16aad69ad13688e8e59a96ad26b52d352d5a44d5a9ab516b35688
  decide +kernel

theorem part_llllllrllrlllrll : start.l.l.l.l.l.l.r.l.l.r.l.l.l.r.l.l.ok := by
  apply Work.checked _ 0x72ccdb519c9a98d6d61cd66ccd41e3d06cd8b1b31ad99b0d9a74ed0e7583d1e0e7a1b0d99a0d6b1ccd353d1e8731ccc6b03a6b999a68756a83d1ea18d6a6b519a60f5aa2cd2ead356916690
  decide +kernel

theorem part_llllllrllrlllrlr : start.l.l.l.l.l.l.r.l.l.r.l.l.l.r.l.r.ok := by
  apply Work.checked _ 0x6b4d72d0f1e0cd6cc6ce35e25b3393506b4d6872d72c8b6b5847a2e436d1d36a1ad7235b31b3667301b4b569d4706e7431ba663399b38d868d74f48f1e831ba33674c74ed0ecc769b01ce79074cdcc306cd8dd91e8731ccc3c7386c6f0e1d8ce98eb1d66873b0399b1ea3d40d9a69ac035a66b4da5d399340d99a6b266ae535728d5a6ad060dab6459a73666acd0ad4f151ad8d99b334369b34b66435ac6ccd99b30756b20f51d5a87a88e9598e9c73346a9b2d51ad3568e67269b931cce3d18e67235683acb541ad338ecad66446cacb340
  decide +kernel

theorem part_llllllrllrlllrl : start.l.l.l.l.l.l.r.l.l.r.l.l.l.r.l.ok :=
  Work.join start.l.l.l.l.l.l.r.l.l.r.l.l.l.r.l (by decide +kernel) part_llllllrllrlllrll part_llllllrllrlllrlr

theorem part_llllllrllrlllrrl : start.l.l.l.l.l.l.r.l.l.r.l.l.l.r.r.l.ok := by
  apply Work.checked _ 0x6d366ad0db436c639b4761c8eb1b3669ac1ad68d6b41b6a31b6a363474e3672d353560d9b0ed613d458366b986d8d9b1ad81ae8db306b358d5a8d99ac6ad43666b30d99acd186cd359ccd836b1b36399a73340d6d61b5ad0359ac6b4d686cd61b3621ad9c730d9c766c6cc0d9ce3743c783c6686b63639e1ce1b8f073a3a7439c70d99a035cb1d3a86ce6668dc66b1b8f0e6366680eb1aeb06d58e67334d581b636ad5036666b334d1b336669a1ad3586ad4d5a8c6b2d6698d666b34c35a6b435a6b440d5a6b46b5b1a33936cd356a1d1c8d5a3b169b665aa3346a0
  decide +kernel

theorem part_llllllrllrlllrrrl : start.l.l.l.l.l.l.r.l.l.r.l.l.l.r.r.r.l.ok := by
  apply Work.checked _ 0x1b356a365b388e4eb44d69b2e711c9d688d9a6b358da5c8669d8a6b58d66c72b4d5a0cd3b1439c6c6ce70e61ce36c6686b4d8d9b1b360f2c1b39c39c731b33660d9b1b363366c60d9b346cd8d9c6cc1ada5b481b2d9358cd5a6b44d5b2696b36886d8e4d35a366a758e8743b1d1b33661b29b3351acd4e59ca36731ae61acd1b33c6356a0ed2d40d9665ad26cb4cb40
  decide +kernel
