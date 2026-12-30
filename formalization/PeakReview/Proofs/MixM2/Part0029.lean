module

public import PeakReview.Proofs.MixM2.Part0028

/-! Mixed root 2, leaves 511091 through 528806 of the proposed subdivision.
The unsigned trace checks both children even if an earlier guard could have closed their parent. -/

@[expose] public section

namespace StatePeaks.Proof.Mesh.Fast.M2

set_option maxHeartbeats 40000000
set_option maxRecDepth 32768

theorem part_llrlrlllllrrllrrlrrlrr : start.l.l.r.l.r.l.l.l.l.l.r.r.l.l.r.r.l.r.r.l.r.r.ok := by
  apply Work.checked _ 0x6b63678c39c738e639c7380ec71cd8db381bb18dd8c37a31b60dd31bb186cb9ab463730366c6cd1b36366c0369b61ce36c39c6d81d36c35b1b360de31d86d3686ec63730db1b41b334d9b1b00db1e1b3b0dd81b63c36746ec07370d71b3a0da6ec1b336701b3636730e66c738e60da6c6c6cb9349cb64d8d98d96c9b2d1a1acad658369ad1b34d9a1b32d9366c69ac8ea80
  decide +kernel

theorem part_llrlrlllllrrllrrlrrlr : start.l.l.r.l.r.l.l.l.l.l.r.r.l.l.r.r.l.r.r.l.r.ok :=
  Work.join start.l.l.r.l.r.l.l.l.l.l.r.r.l.l.r.r.l.r.r.l.r (by decide +kernel) part_llrlrlllllrrllrrlrrlrl part_llrlrlllllrrllrrlrrlrr

theorem part_llrlrlllllrrllrrlrrl : start.l.l.r.l.r.l.l.l.l.l.r.r.l.l.r.r.l.r.r.l.ok :=
  Work.join start.l.l.r.l.r.l.l.l.l.l.r.r.l.l.r.r.l.r.r.l (by decide +kernel) part_llrlrlllllrrllrrlrrll part_llrlrlllllrrllrrlrrlr

theorem part_llrlrlllllrrllrrlrrr : start.l.l.r.l.r.l.l.l.l.l.r.r.l.l.r.r.l.r.r.r.ok := by
  apply Work.checked _ 0x1e70ee0db36746cec06d9b35c03ccdc1ddd1b036ceb4d9b0039ce3670f1c6cd81ce39c3c71d83673361b39c6c1ccd8e71b01b5ce1b39c0d9ce1b39c1b368d9b34356cd01b6370d738d8e71b039c6b4da1ccd8e66c365acd039b473a3666cd07368d5b34359b346d407d878d878f03c7879873d81b98cdb1b1ce1b6370e700dcce70f1c6e381ccda3c71d83673361b39c6c1ccd8e71b00e67c71ce1e70f1c0793c71cc78e39c1b4d3639a6c6b01b6370d9ce3639c6c0e71ad8da1ccd8e66c365b3400
  decide +kernel

theorem part_llrlrlllllrrllrrlrr : start.l.l.r.l.r.l.l.l.l.l.r.r.l.l.r.r.l.r.r.ok :=
  Work.join start.l.l.r.l.r.l.l.l.l.l.r.r.l.l.r.r.l.r.r (by decide +kernel) part_llrlrlllllrrllrrlrrl part_llrlrlllllrrllrrlrrr

theorem part_llrlrlllllrrllrrlr : start.l.l.r.l.r.l.l.l.l.l.r.r.l.l.r.r.l.r.ok :=
  Work.join start.l.l.r.l.r.l.l.l.l.l.r.r.l.l.r.r.l.r (by decide +kernel) part_llrlrlllllrrllrrlrl part_llrlrlllllrrllrrlrr

theorem part_llrlrlllllrrllrrl : start.l.l.r.l.r.l.l.l.l.l.r.r.l.l.r.r.l.ok :=
  Work.join start.l.l.r.l.r.l.l.l.l.l.r.r.l.l.r.r.l (by decide +kernel) part_llrlrlllllrrllrrll part_llrlrlllllrrllrrlr

theorem part_llrlrlllllrrllrrrll : start.l.l.r.l.r.l.l.l.l.l.r.r.l.l.r.r.r.l.l.ok := by
  apply Work.checked _ 0x7e83c3f0f077b07c0771ce1e1b8dc390f38d8e67303b1d81ec9c730f670e3b2703ab475a83a746c1f1c3e3c0f3362771b1c9b31a0ecd1e66c1ba86c83ead81fa077ce07d80f79c1ec03b64ec8ee19b0799b8e366397203ec38f38707d8cd9b181d68f5603f0f07ec1e07b867278b43e70e3ce1c36607c9c730f6666b03ab475a603a75a1b361ba340d9ca795a93b2b94c36393a9d59198738ce7163ce2cd947b19c9ac1d8ec1b26ca795a8eab950dc393941ad358d9a6b03669cd8d2d478d9398ec6c9a738d21ad4ad34d96c95a9a86d48
  decide +kernel

theorem part_llrlrlllllrrllrrrlrl : start.l.l.r.l.r.l.l.l.l.l.r.r.l.l.r.r.r.l.r.l.ok := by
  apply Work.checked _ 0x1b363670f1b23d3ac1ac69d8d934366f073c3686cd8d9c1ead4756a0ec393d3ac1b31a0e66c738d86d1b529b2d9a3346cad4738d8e71b0d56cb0d5ac94e669ce361b1d28d6a56ca0e5666d2b94d51d0
  decide +kernel

theorem part_llrlrlllllrrllrrrlrrl : start.l.l.r.l.r.l.l.l.l.l.r.r.l.l.r.r.r.l.r.r.l.ok := by
  apply Work.checked _ 0x1cd8d98f18eab5a1f2b41ce1ce26d95b29a36cd8ccd60dc364366c6cd875a3647acd51d9a6a0ec3b18eac5b5a3ab41b386b8c0d9c6d26b1cad1b35a8d6a4d6d23659a0
  decide +kernel

theorem part_llrlrlllllrrllrrrlrrr : start.l.l.r.l.r.l.l.l.l.l.r.r.l.l.r.r.r.l.r.r.r.ok := by
  apply Work.checked _ 0x6ec736c6c0fad80eed837ce01edb1e7007d8ec39d07c71b079c6c3b8c0fc71ce1ce361ce3639c6c01e71ec383dd86c0f64ce987b2b6501df3a06f603de707b00ed936c8ee19b0799b8e366397203db838ee38707b39c339c6c6075a3d58074e8e9d0ecc75a6c1b60d9b586cd80ec7636b35a07b1da6c07b6d80fd80f5b99ce01edce39c00f99ce1ce39c1b39c366c07cce70e66c07ce3636639c6c6cc0f9c738738d8738e70d9b003e61ec1ed9b0e0f6cd8701eb628f650f951ece280ec7987663b307666ca72d43ce8d8dc64d96ca0dac9b5906e8e9d0ecc76686e00
  decide +kernel

theorem part_llrlrlllllrrllrrrlrr : start.l.l.r.l.r.l.l.l.l.l.r.r.l.l.r.r.r.l.r.r.ok :=
  Work.join start.l.l.r.l.r.l.l.l.l.l.r.r.l.l.r.r.r.l.r.r (by decide +kernel) part_llrlrlllllrrllrrrlrrl part_llrlrlllllrrllrrrlrrr

theorem part_llrlrlllllrrllrrrlr : start.l.l.r.l.r.l.l.l.l.l.r.r.l.l.r.r.r.l.r.ok :=
  Work.join start.l.l.r.l.r.l.l.l.l.l.r.r.l.l.r.r.r.l.r (by decide +kernel) part_llrlrlllllrrllrrrlrl part_llrlrlllllrrllrrrlrr

theorem part_llrlrlllllrrllrrrl : start.l.l.r.l.r.l.l.l.l.l.r.r.l.l.r.r.r.l.ok :=
  Work.join start.l.l.r.l.r.l.l.l.l.l.r.r.l.l.r.r.r.l (by decide +kernel) part_llrlrlllllrrllrrrll part_llrlrlllllrrllrrrlr

theorem part_llrlrlllllrrllrrrrl : start.l.l.r.l.r.l.l.l.l.l.r.r.l.l.r.r.r.r.l.ok := by
  apply Work.checked _ 0x1bdc18d7ce0fc037a3871dac36539c87d0f31e61b48de8e0f1ad366a1ce331da36580f386cd6a391f0d1cdc364f18d61b366b0dc6cd399a1b68c3ce1cea390d9ce1b38770d91adaa4d072ad3536c59a72a72b20
  decide +kernel

theorem part_llrlrlllllrrllrrrrrl : start.l.l.r.l.r.l.l.l.l.l.r.r.l.l.r.r.r.r.r.l.ok := by
  apply Work.checked _ 0x1d3a36747336c0e9b61b4e3636c7646d306d8d6c365b30371acd9c1ce3669ccd836d1d40dc6d35c1b4da356cc1b39c371b06b4d5a8d669b34d135ab54836c6b61ce36c39c6b606d8db0de31b61b4da1bb18dcc36c6d0366c6cd86d34d369b46c073a3671ccda0e6d1d38d8db1d1b306d8d6c365b207368d746cec0db1b61b33660d9b3707368d6b035a6b61b34d9a1b32d64d9b1a6ac8ea86b4d6a3659b2d440d6c6cd871ad49ca6da2cd1ad4ae5346cd8d9b30d5acd0d9a6cc4d5b345a369ad871b52728d99b3871c9b529d4ac0
  decide +kernel

theorem part_llrlrlllllrrllrrrrrr : start.l.l.r.l.r.l.l.l.l.l.r.r.l.l.r.r.r.r.r.r.ok := by
  apply Work.checked _ 0x1e33e707ce03b8786d9b35d03e700ee635ce06e70d738359a9b2d9079d0f31e706ad60738d99c9b36390dc6d1ad4c3c6cd366a1b3a341cd738733c70367387339c1b36366cc365b340f98dce06e70d738369ad4740e6d1ce3666cd06cda356cd0d99b346d41ce366726cd8e4371b46b480
  decide +kernel

theorem part_llrlrlllllrrllrrrrr : start.l.l.r.l.r.l.l.l.l.l.r.r.l.l.r.r.r.r.r.ok :=
  Work.join start.l.l.r.l.r.l.l.l.l.l.r.r.l.l.r.r.r.r.r (by decide +kernel) part_llrlrlllllrrllrrrrrl part_llrlrlllllrrllrrrrrr

theorem part_llrlrlllllrrllrrrr : start.l.l.r.l.r.l.l.l.l.l.r.r.l.l.r.r.r.r.ok :=
  Work.join start.l.l.r.l.r.l.l.l.l.l.r.r.l.l.r.r.r.r (by decide +kernel) part_llrlrlllllrrllrrrrl part_llrlrlllllrrllrrrrr

theorem part_llrlrlllllrrllrrr : start.l.l.r.l.r.l.l.l.l.l.r.r.l.l.r.r.r.ok :=
  Work.join start.l.l.r.l.r.l.l.l.l.l.r.r.l.l.r.r.r (by decide +kernel) part_llrlrlllllrrllrrrl part_llrlrlllllrrllrrrr

theorem part_llrlrlllllrrllrr : start.l.l.r.l.r.l.l.l.l.l.r.r.l.l.r.r.ok :=
  Work.join start.l.l.r.l.r.l.l.l.l.l.r.r.l.l.r.r (by decide +kernel) part_llrlrlllllrrllrrl part_llrlrlllllrrllrrr

theorem part_llrlrlllllrrllr : start.l.l.r.l.r.l.l.l.l.l.r.r.l.l.r.ok :=
  Work.join start.l.l.r.l.r.l.l.l.l.l.r.r.l.l.r (by decide +kernel) part_llrlrlllllrrllrl part_llrlrlllllrrllrr

theorem part_llrlrlllllrrll : start.l.l.r.l.r.l.l.l.l.l.r.r.l.l.ok :=
  Work.join start.l.l.r.l.r.l.l.l.l.l.r.r.l.l (by decide +kernel) part_llrlrlllllrrlll part_llrlrlllllrrllr

theorem part_llrlrlllllrrlrll : start.l.l.r.l.r.l.l.l.l.l.r.r.l.r.l.l.ok := by
  apply Work.checked _ 0x6ab56a4
  decide +kernel

theorem part_llrlrlllllrrlrlrll : start.l.l.r.l.r.l.l.l.l.l.r.r.l.r.l.r.l.l.ok := by
  apply Work.checked _ 0x7cb4b9499b55ad249a9e565d2ba5238d6863356b2d2d6a952d5aad6925ab52d2498
  decide +kernel

theorem part_llrlrlllllrrlrlrlrll : start.l.l.r.l.r.l.l.l.l.l.r.r.l.r.l.r.l.r.l.l.ok := by
  apply Work.checked _ 0x1ea4b4bab267aa498c
  decide +kernel

theorem part_llrlrlllllrrlrlrlrlrl : start.l.l.r.l.r.l.l.l.l.l.r.r.l.r.l.r.l.r.l.r.l.ok := by
  apply Work.checked _ 0x6acd956a96ad9530
  decide +kernel

theorem part_llrlrlllllrrlrlrlrlrrl : start.l.l.r.l.r.l.l.l.l.l.r.r.l.r.l.r.l.r.l.r.r.l.ok := by
  apply Work.checked _ 0x1e71d4f388ea79c41ce3a9d41b3635b0d9b03ce3a9d91a39c7530e560f38ea750db636c26da7611b66d84dcb620e71ce1f1c4f8e236d8db09b69d840d9b1ad1b3636681e71d4c74b51ce39c3b267487540f99b85ccd89cd398b5c90d6ad8ad5a943b8e2e66e13671733621d9b1726ad8a0d6c3a5d531366b64db22e9356b451b2b653546ce9a78c5ae49ad368ba43656ab52b506ad1ad20
  decide +kernel

theorem part_llrlrlllllrrlrlrlrlrrr : start.l.l.r.l.r.l.l.l.l.l.r.r.l.r.l.r.l.r.l.r.r.r.ok := by
  apply Work.checked _ 0x79c753a86db1d84ed3b08db3689b9690738e70f8e27c711b6c76136d3b081b3635a366c6b40f38e635a8e71ce1d92e90e83d31b99373237389b710db2d9a26ea46cba4d0ea751b9937321b9b1b61372d2356b6626ea40d696cd3506f25a5ccf24d510ec66cd6c9b45d26ad68a365c96a8d9cd398b5c935a6d17486cad5a95a835a3a4d966ca754ac6a6cd94e56b515d4a35a56450
  decide +kernel

theorem part_llrlrlllllrrlrlrlrlrr : start.l.l.r.l.r.l.l.l.l.l.r.r.l.r.l.r.l.r.l.r.r.ok :=
  Work.join start.l.l.r.l.r.l.l.l.l.l.r.r.l.r.l.r.l.r.l.r.r (by decide +kernel) part_llrlrlllllrrlrlrlrlrrl part_llrlrlllllrrlrlrlrlrrr

theorem part_llrlrlllllrrlrlrlrlr : start.l.l.r.l.r.l.l.l.l.l.r.r.l.r.l.r.l.r.l.r.ok :=
  Work.join start.l.l.r.l.r.l.l.l.l.l.r.r.l.r.l.r.l.r.l.r (by decide +kernel) part_llrlrlllllrrlrlrlrlrl part_llrlrlllllrrlrlrlrlrr

theorem part_llrlrlllllrrlrlrlrl : start.l.l.r.l.r.l.l.l.l.l.r.r.l.r.l.r.l.r.l.ok :=
  Work.join start.l.l.r.l.r.l.l.l.l.l.r.r.l.r.l.r.l.r.l (by decide +kernel) part_llrlrlllllrrlrlrlrll part_llrlrlllllrrlrlrlrlr

theorem part_llrlrlllllrrlrlrlrr : start.l.l.r.l.r.l.l.l.l.l.r.r.l.r.l.r.l.r.r.ok := by
  apply Work.checked _ 0x79c757388ee71079c1ab3669a83ce3b6463cc366ac0f95ca3b362d0f95a0d9b0ecd8b9a73135b16b921d6c5ab5247671b3616ce35b08ecd8b5b13506b60e9666ba483d1e87cae51d9b1687cad41b361d4ce303b34d4d53669b283b266733a18
  decide +kernel

theorem part_llrlrlllllrrlrlrlr : start.l.l.r.l.r.l.l.l.l.l.r.r.l.r.l.r.l.r.ok :=
  Work.join start.l.l.r.l.r.l.l.l.l.l.r.r.l.r.l.r.l.r (by decide +kernel) part_llrlrlllllrrlrlrlrl part_llrlrlllllrrlrlrlrr

theorem part_llrlrlllllrrlrlrl : start.l.l.r.l.r.l.l.l.l.l.r.r.l.r.l.r.l.ok :=
  Work.join start.l.l.r.l.r.l.l.l.l.l.r.r.l.r.l.r.l (by decide +kernel) part_llrlrlllllrrlrlrll part_llrlrlllllrrlrlrlr

theorem part_llrlrlllllrrlrlrrl : start.l.l.r.l.r.l.l.l.l.l.r.r.l.r.l.r.r.l.ok := by
  apply Work.checked _ 0x1ad9572a5eaa2b6548cb56a6ba55464
  decide +kernel

theorem part_llrlrlllllrrlrlrrrl : start.l.l.r.l.r.l.l.l.l.l.r.r.l.r.l.r.r.r.l.ok := by
  apply Work.checked _ 0x73a3b86762763346cab654798cec63b86762367519a6ca83a9d686aad690f5513b1d86cd353553c669b31b2ad506c9b28e6719ce8a72aad95ca692ba943d8ce98f386770c35b2e467a26ce8cd0d9a7633a61da6d833ad1366b467a2074b5a96cd350795a96b4e5350c73a3b8676278cd1b2ad951e70cee18ee19d88d9d19a9b2a0ea75a1aab590f5511e3c8d9c34d95b29d52b1a9b365395a95d4a395915caab65729a4a0d556ab54c36aa4
  decide +kernel

theorem part_llrlrlllllrrlrlrrrr : start.l.l.r.l.r.l.l.l.l.l.r.r.l.r.l.r.r.r.r.ok := by
  apply Work.checked _ 0x1d69ad1f1c2f384ece19d621ad3c979279c2f3840ecd8e8d6c60eb35356359cad41e83d33a4f319d8c35b2e467a26ce8cd0d69d33a4769d82eb1366b467a206b5a5b34d41e56a5ab94d0c3b19b36c9b459ab5a28d95a3b398b5c9369b45a1b2b5a560e8e9355b29d4ac69b64d356a57528e55143acf319e623ad07666a1d9d8a750ec1d69b347b1e0cf4f04ecd8675a306b4d68f317989ec70bd3c103b3635a366c740eb35a356369b1d8ad41e81ecd8b5a4d9cc5ae4875b15ad2876c6c5ad23b362d35b141ad1ae49b36c9b45a6ad68a365c96a366ce62d724d69b45a1b2b5a95a0d68e9037496a99e964cdd24c356a5d8cb94c4
  decide +kernel

theorem part_llrlrlllllrrlrlrrr : start.l.l.r.l.r.l.l.l.l.l.r.r.l.r.l.r.r.r.ok :=
  Work.join start.l.l.r.l.r.l.l.l.l.l.r.r.l.r.l.r.r.r (by decide +kernel) part_llrlrlllllrrlrlrrrl part_llrlrlllllrrlrlrrrr

theorem part_llrlrlllllrrlrlrr : start.l.l.r.l.r.l.l.l.l.l.r.r.l.r.l.r.r.ok :=
  Work.join start.l.l.r.l.r.l.l.l.l.l.r.r.l.r.l.r.r (by decide +kernel) part_llrlrlllllrrlrlrrl part_llrlrlllllrrlrlrrr

theorem part_llrlrlllllrrlrlr : start.l.l.r.l.r.l.l.l.l.l.r.r.l.r.l.r.ok :=
  Work.join start.l.l.r.l.r.l.l.l.l.l.r.r.l.r.l.r (by decide +kernel) part_llrlrlllllrrlrlrl part_llrlrlllllrrlrlrr

theorem part_llrlrlllllrrlrl : start.l.l.r.l.r.l.l.l.l.l.r.r.l.r.l.ok :=
  Work.join start.l.l.r.l.r.l.l.l.l.l.r.r.l.r.l (by decide +kernel) part_llrlrlllllrrlrll part_llrlrlllllrrlrlr

theorem part_llrlrlllllrrlrrll : start.l.l.r.l.r.l.l.l.l.l.r.r.l.r.r.l.l.ok := by
  apply Work.checked _ 0x7cce1b38c78e336699b6360d9b18735a4d65ad21e6730e6cd8c36a6b5903ad590eb354cd69ad1aa18d9b16cd86cb1ae38d8d91d38e61d8db239b0db1d8355ad236596a9ab2d44da71b1b536398746acad95a5a2365a5a6ad28f1c66cd34d9b1b06d4d8d1b8d8e70dd1d8355ac8d5c9a5aa6acb511b2d69359681ab531ab4d68d556ab548c3ab35a534d9aac6b09d1ad4b35a56a5ad2b5a531350
  decide +kernel

theorem part_llrlrlllllrrlrrlr : start.l.l.r.l.r.l.l.l.l.l.r.r.l.r.r.l.r.ok := by
  apply Work.checked _ 0x1dcd1ce1e383d4366c8d99b3346cd8798f306b4c6ad4d5a33590d66b1b1b26b435ad31ac6d64dcb21d33726c0da9355aa66ae54c4e66a6d1acd31d8d36359a1b526b33569b0b1b3364da6c6b23936a51acce669c3364d6b168d61b363668e6730d9b1ce0d59a6cc359a9acd18e66c9b46b351b36399a399ac1ad986b34d5a6b08dab49b4399c6b86c6c9acce669c38da46b41b49aab656a5a23a974ad2d695d2919a6cb93356a3659a8d6a8cd0
  decide +kernel

theorem part_llrlrlllllrrlrrl : start.l.l.r.l.r.l.l.l.l.l.r.r.l.r.r.l.ok :=
  Work.join start.l.l.r.l.r.l.l.l.l.l.r.r.l.r.r.l (by decide +kernel) part_llrlrlllllrrlrrll part_llrlrlllllrrlrrlr

theorem part_llrlrlllllrrlrrrllll : start.l.l.r.l.r.l.l.l.l.l.r.r.l.r.r.r.l.l.l.l.ok := by
  apply Work.checked _ 0x1f18ba93d9b0db36076ad31b641ecd9b03d66b0dab4c074b9c6c738d81d4e8ece263d930d5a8d5b25ad4a6b46c6cb68b5a535a5ad4a35861b6ce1d0e6cc36d9b0db21b7270369b1b3586cb99a0ec9d1cc74b4764ec8ec9d0ec9721ab591b2d699a21b4d6366c568ecd1b2b4355a98d65a94e669cad26b5363656a46b5274a1f43d66ce03f603b38d835a6ce2d535b16b4a356366ce2d651ad350d83d9b0db3606dad26d076b6366c0f670db481b63c399a6e360764ec8ec9d91a3a751d930d5a8d5a96b529b46c6cb68b65a53a5d4a361d03d361d87a3b06b586acba91b4d8d96c94da6cc6ccb43556a98d56ca581ab52ad5ac9533559b2b52a6a0
  decide +kernel

theorem part_llrlrlllllrrlrrrlllr : start.l.l.r.l.r.l.l.l.l.l.r.r.l.r.r.r.l.l.l.r.ok := by
  apply Work.checked _ 0x1dbcf0dc0d9c799d3a01e7b07c1e71b1cd80fb0f81d366c6d3439e9cc0ea751b34d9b007771b80dbcce0dec1f07a673003ad9b0eb1a8d9b1acd86ce365a35a4371e1ad1aa6b98dcc35a35a50f274c72d9b0eb1ac86d68d8dc786b46b280
  decide +kernel

theorem part_llrlrlllllrrlrrrlll : start.l.l.r.l.r.l.l.l.l.l.r.r.l.r.r.r.l.l.l.ok :=
  Work.join start.l.l.r.l.r.l.l.l.l.l.r.r.l.r.r.r.l.l.l (by decide +kernel) part_llrlrlllllrrlrrrllll part_llrlrlllllrrlrrrlllr

theorem part_llrlrlllllrrlrrrllr : start.l.l.r.l.r.l.l.l.l.l.r.r.l.r.r.r.l.l.r.ok := by
  apply Work.checked _ 0x7f99c04f93674c3b1d6360f1b603ec3b98d9ac3c6d8360fa1eb366c07e81dc71b0736716a9b362d69472b46cd9c5aa359a86b03c71e1d8765b247a6c3b0f4760d6b0d597520f61f1c785b98d6c3c6d8341cead88f1c78761d96b240d9aac6b46cd8d680
  decide +kernel

theorem part_llrlrlllllrrlrrrll : start.l.l.r.l.r.l.l.l.l.l.r.r.l.r.r.r.l.l.ok :=
  Work.join start.l.l.r.l.r.l.l.l.l.l.r.r.l.r.r.r.l.l (by decide +kernel) part_llrlrlllllrrlrrrlll part_llrlrlllllrrlrrrllr

theorem part_llrlrlllllrrlrrrlrlll : start.l.l.r.l.r.l.l.l.l.l.r.r.l.r.r.r.l.r.l.l.l.ok := by
  apply Work.checked _ 0x1e4e3719ac6c8cd96c9b1b34d92d94d665a86cd3a2e46cd8b66c4e65b3623656ca5a9b3393652d643669ac6e3635a146acd8e8d594d966b2c5a86cd8d9b0da8d96c9b46ad9368b5a4d596a1b3663668b64366c6b46a9ab363a35940
  decide +kernel

theorem part_llrlrlllllrrlrrrlrllrl : start.l.l.r.l.r.l.l.l.l.l.r.r.l.r.r.r.l.r.l.l.r.l.ok := by
  apply Work.checked _ 0x1f88f8f50f836c7361b380e5f1ce1ce0771b61b7388d5bb1e106e70dd46dce206cd8d9b0d9b1b3600ee71e0f71e13738e70e73821dccd39b09ad96c907b8f08f99c4dccd39b081b360e7a6b06f41cd8e70ec7381ad35356cda366d09b2d96cd443669b361ccb7861baa4d8366d9b1b61356cda366d086cd3c64d6b4b6926ea90366c5ad26cb9900
  decide +kernel

theorem part_llrlrlllllrrlrrrlrllrr : start.l.l.r.l.r.l.l.l.l.l.r.r.l.r.r.r.l.r.l.l.r.r.ok := by
  apply Work.checked _ 0x6f3b0e703d8db0de70c6af63c1837361e98de70c0d9b1b361b3639c0379c1bc1ae71ce1ce39c06bb1c36c6e986cb5b4db06365cd5c8c1b636c357b1e0c6cb66d36c181b36366c366c6cd80396e3c1cb71e073ad83c39b1ce1d8e70356a6e71b1ce3984d96cb99a21b2de1b0f1978f08dd49a1b36e39c39ce09ab9c6c738d843c65e326b56c93681b32e9356a0e71b4d8738e9b0738e70e71ce06ce364d96c8d6b526c366c6e31b33646c365a9b33646cb65b35137521cf0d8f1e1366c6cc35836696a9b362d6900
  decide +kernel

theorem part_llrlrlllllrrlrrrlrllr : start.l.l.r.l.r.l.l.l.l.l.r.r.l.r.r.r.l.r.l.l.r.ok :=
  Work.join start.l.l.r.l.r.l.l.l.l.l.r.r.l.r.r.r.l.r.l.l.r (by decide +kernel) part_llrlrlllllrrlrrrlrllrl part_llrlrlllllrrlrrrlrllrr

theorem part_llrlrlllllrrlrrrlrll : start.l.l.r.l.r.l.l.l.l.l.r.r.l.r.r.r.l.r.l.l.ok :=
  Work.join start.l.l.r.l.r.l.l.l.l.l.r.r.l.r.r.r.l.r.l.l (by decide +kernel) part_llrlrlllllrrlrrrlrlll part_llrlrlllllrrlrrrlrllr

theorem part_llrlrlllllrrlrrrlrlr : start.l.l.r.l.r.l.l.l.l.l.r.r.l.r.r.r.l.r.l.r.ok := by
  apply Work.checked _ 0x1e4eee8d80fe40f278f0cee36b0e70dd873807d86e61e3c0f1e1e61e3d81b98b6c71ce1b8dc39c01f8f0f03e39c3c70e6731ad1b3636680e5f1c7387b0f1c074f1c731e38e706d34d8d9b1ac01f13f1c7381cf0e3b66c36c37387600fc5b360eb1ec39c3c70e67346cd1b398d9b000
  decide +kernel

theorem part_llrlrlllllrrlrrrlrl : start.l.l.r.l.r.l.l.l.l.l.r.r.l.r.r.r.l.r.l.ok :=
  Work.join start.l.l.r.l.r.l.l.l.l.l.r.r.l.r.r.r.l.r.l (by decide +kernel) part_llrlrlllllrrlrrrlrll part_llrlrlllllrrlrrrlrlr

theorem part_llrlrlllllrrlrrrlrr : start.l.l.r.l.r.l.l.l.l.l.r.r.l.r.r.r.l.r.r.ok := by
  apply Work.checked _ 0x7f8e381f8b67361ce01fc80f47c761e1ce3366c73807ce3c1e3e50f8366c3b71c5e3b0dd821d74ce62d6907b8e23b99c5d339881b3601fc43f1f33887c1b3601d6cd86c6cd8d9b0da1b335a36366c6b46a872d9b0d8d99acd686cd00
  decide +kernel

theorem part_llrlrlllllrrlrrrlr : start.l.l.r.l.r.l.l.l.l.l.r.r.l.r.r.r.l.r.ok :=
  Work.join start.l.l.r.l.r.l.l.l.l.l.r.r.l.r.r.r.l.r (by decide +kernel) part_llrlrlllllrrlrrrlrl part_llrlrlllllrrlrrrlrr

theorem part_llrlrlllllrrlrrrl : start.l.l.r.l.r.l.l.l.l.l.r.r.l.r.r.r.l.ok :=
  Work.join start.l.l.r.l.r.l.l.l.l.l.r.r.l.r.r.r.l (by decide +kernel) part_llrlrlllllrrlrrrll part_llrlrlllllrrlrrrlr

theorem part_llrlrlllllrrlrrrrlll : start.l.l.r.l.r.l.l.l.l.l.r.r.l.r.r.r.r.l.l.l.ok := by
  apply Work.checked _ 0x1b366c399b383e5a4f28761eb49b5a43c1d2e435b1b61dcad47b1983acda0eb183d1c7386ec8f0da706ccd4e669b21ab4d3b19a69ab0d5b231ce3639c730d56cb4365ac991acd359ac32d5b251cece0de4366c6c3771b06ecc1b8e8e6c0d69b1ac9b363543b19a763346ad1d8cec63968f15a86cb59a1d523c71ce1bc8f0d9c1b2d4d9a6c86b4d3c669a6c356c8c399ca69ac6ccd94d6a3568751a9b34d66c28366c56ad1b2b51aabaa55a90
  decide +kernel

theorem part_llrlrlllllrrlrrrrllr : start.l.l.r.l.r.l.l.l.l.l.r.r.l.r.r.r.r.l.l.r.ok := by
  apply Work.checked _ 0x1d8eb636c1d9b1ccd80ec76c366b36680fd81f81f8ce707a66c0f726b4079c3d83d931ea072f4d876d035ce39c39c64e71b1ce2d06cdce1b1ce36365a81b4d95a4da6cb4a0e9d8763b30765b29ad0ece365a365ca0da9b5900f671ce398e7380763ad36c366c733601fb0e1b39d1b9c360e7a3a703b1b2b1d8d5681ccf4d879c0d738dc39c6c4e9d1b1b8b41b35ce1cb4c738d8d96c81ce5693a6cad48036c6cd87b2b650f66c5839c73839c6874e8f58eb0761d8c1b34da3669b343666a6cd1a369ad46ad588e9ad86749b2c366c6ccd8e71b06b4da3591ab5a365b34365a9ad91a1ad8db0d6a356a4e7467480
  decide +kernel

theorem part_llrlrlllllrrlrrrrll : start.l.l.r.l.r.l.l.l.l.l.r.r.l.r.r.r.r.l.l.ok :=
  Work.join start.l.l.r.l.r.l.l.l.l.l.r.r.l.r.r.r.r.l.l (by decide +kernel) part_llrlrlllllrrlrrrrlll part_llrlrlllllrrlrrrrllr

theorem part_llrlrlllllrrlrrrrlrl : start.l.l.r.l.r.l.l.l.l.l.r.r.l.r.r.r.r.l.r.l.ok := by
  apply Work.checked _ 0x1af5b0dce36076b49b907ae83d636b481d8d639874cce53ca356c9729a9a6b4b6535a5d28d8356986db386d90d9b30edc6c36cc1cdc9b0366c6b26cd8d583b19a763346ad4766c33a4f15a86cb5986b5486b4d8d953cc6ab435a35694d699a6ad26b4d4d8d95a4751a878f660f8399b0ead35a5aca358db1b2d1ad341ad0f66c36cd81dad26d07b3a0f6636c81b8d6398763393b3193d8c8d6a5d29a69ad2d694e97528d8355a983ce1d1e3b06b61acea26cd4d8d9953b1aa356a356a940e96caba952d66ad2a60
  decide +kernel

theorem part_llrlrlllllrrlrrrrlrr : start.l.l.r.l.r.l.l.l.l.l.r.r.l.r.r.r.r.l.r.r.ok := by
  apply Work.checked _ 0x1be787c0d9c798e8f1e600f9e1f07a3b0f1c0f8c78cdc798d83c78dcc0db1b2a798d5a00fcf0f01ef43e0f1c7878e3c7003b9c738366c68d9b1b34d8e6c6c1ad368d90dc71b2d1ad26cd8dc35a8d690e9b38c6e74738366c6a1d6366c4d9c6cb46b480
  decide +kernel

theorem part_llrlrlllllrrlrrrrlr : start.l.l.r.l.r.l.l.l.l.l.r.r.l.r.r.r.r.l.r.ok :=
  Work.join start.l.l.r.l.r.l.l.l.l.l.r.r.l.r.r.r.r.l.r (by decide +kernel) part_llrlrlllllrrlrrrrlrl part_llrlrlllllrrlrrrrlrr

theorem part_llrlrlllllrrlrrrrl : start.l.l.r.l.r.l.l.l.l.l.r.r.l.r.r.r.r.l.ok :=
  Work.join start.l.l.r.l.r.l.l.l.l.l.r.r.l.r.r.r.r.l (by decide +kernel) part_llrlrlllllrrlrrrrll part_llrlrlllllrrlrrrrlr

theorem part_llrlrlllllrrlrrrrrlll : start.l.l.r.l.r.l.l.l.l.l.r.r.l.r.r.r.r.r.l.l.l.ok := by
  apply Work.checked _ 0x6cd9b0d9ce360d69a6cd35839c67389d0d9ac6cd6866ab5a48d9b1b3661ab59a1b336626ad9a2d0d99ac733a1b51b49b34d9c38e46cb64aea50dce1d86cd98d9cc1ce339c6365a1d3a3635a66cd311b366c36738d835a6c6b34d60e71b1ce31d4366b1b35a1c6ab5a486e3c35a369c6ce86d0d96d236669b3636166cb64a0
  decide +kernel
