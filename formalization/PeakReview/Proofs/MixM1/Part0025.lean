module

public import PeakReview.Proofs.MixM1.Part0024

/-! Mixed root 1, leaves 490261 through 509718 of the proposed subdivision.
The unsigned trace checks both children even if an earlier guard could have closed their parent. -/

@[expose] public section

namespace StatePeaks.Proof.Mesh.Fast.M1

set_option maxHeartbeats 40000000
set_option maxRecDepth 32768

theorem part_llrlrllrrlrrrllrrrll : start.l.l.r.l.r.l.l.r.r.l.r.r.r.l.l.r.r.r.l.l.ok := by
  apply Work.checked _ 0x1d788bc9d987671b3607d03ce1b9d81e63ad8d83b8766b8079c3cc7663b3601d6c6e0f338d9c0eb6367306b6746cec03ce39e0e787383761cec1d99b300f398dc1e663b8d981d99b38738e760e78763800f93b30ece1e83e079b46d9d381e307ccd8e61dc761cf01d71b360e5d3b0f31d98079d86f03d9a9cd0399da6e606ce3ab666807993b383cccd987c761cec03b387a1f1d873c0f66b1b36003ecd9a36c0d766a6cd035ac9b3674366cc0d9d56a3c1ad935d46a0f47a1ecd9b0d9b035d9ac6cd806ce9c367599b30f000
  decide +kernel

theorem part_llrlrllrrlrrrllrrrlrl : start.l.l.r.l.r.l.l.r.r.l.r.r.r.l.l.r.r.r.l.r.l.ok := by
  apply Work.checked _ 0x1ecd8d8d9c6e074d6c6cd873a3a7601dc6c766835b31ce8e9d83ad901d96ce0eccd8e71b80ece3a1e71b8766c01ece1d68365b38759b360ed40de31d2d6983b38e87b38769b01ba6376300de4f3366c0fa076c70e6c6ce7035cda1b3c0da71b38db07631b68d9b3a0e83a6b8d9b0e9d8763b01db1c366b1b8e9d01cb670ed36c1d5b340db1c6ce36c1dc3d00d9b1b1b38dc1da91e8b96c87a2e66c4d73a3886ccd9c3b34d9b0d6cc0d9b1b1b8e3670756cc60dac5ad391cea2ec71b100
  decide +kernel

theorem part_llrlrllrrlrrrllrrrlrr : start.l.l.r.l.r.l.l.r.r.l.r.r.r.l.l.r.r.r.l.r.r.ok := by
  apply Work.checked _ 0x1e63cec0ec7a70763cda03cc763cce700f4e1d9b1b0766b60eb6366c0771b8738e706ec3760eb35b0076c70ecc771cc0eccd9c1d9c6e1ce39c00dcec1b9c1d9b6839cd81bb1d8373b03b8766b607635b601d366b61acd9c0dce1b8d9b03cc6b6706e363cd8366e1e700eb6366c36746ce701e6366b46b8d9d01b98dd873b0759b3606e8dd83b35800
  decide +kernel

theorem part_llrlrllrrlrrrllrrrlr : start.l.l.r.l.r.l.l.r.r.l.r.r.r.l.l.r.r.r.l.r.ok :=
  Work.join start.l.l.r.l.r.l.l.r.r.l.r.r.r.l.l.r.r.r.l.r (by decide +kernel) part_llrlrllrrlrrrllrrrlrl part_llrlrllrrlrrrllrrrlrr

theorem part_llrlrllrrlrrrllrrrl : start.l.l.r.l.r.l.l.r.r.l.r.r.r.l.l.r.r.r.l.ok :=
  Work.join start.l.l.r.l.r.l.l.r.r.l.r.r.r.l.l.r.r.r.l (by decide +kernel) part_llrlrllrrlrrrllrrrll part_llrlrllrrlrrrllrrrlr

theorem part_llrlrllrrlrrrllrrrr : start.l.l.r.l.r.l.l.r.r.l.r.r.r.l.l.r.r.r.r.ok := by
  apply Work.checked _ 0x6bdc6c1edc03979c3d83e33666c1da761b336603ce1d6cc73366c01e70ef303786c79b1b361b39b01bb0de0ed8db0d99b3079b46cd9c003f305f31d6cd818f179c3760f38d9b0d9b1b3603e3875b38738d9b000
  decide +kernel

theorem part_llrlrllrrlrrrllrrr : start.l.l.r.l.r.l.l.r.r.l.r.r.r.l.l.r.r.r.ok :=
  Work.join start.l.l.r.l.r.l.l.r.r.l.r.r.r.l.l.r.r.r (by decide +kernel) part_llrlrllrrlrrrllrrrl part_llrlrllrrlrrrllrrrr

theorem part_llrlrllrrlrrrllrr : start.l.l.r.l.r.l.l.r.r.l.r.r.r.l.l.r.r.ok :=
  Work.join start.l.l.r.l.r.l.l.r.r.l.r.r.r.l.l.r.r (by decide +kernel) part_llrlrllrrlrrrllrrl part_llrlrllrrlrrrllrrr

theorem part_llrlrllrrlrrrllr : start.l.l.r.l.r.l.l.r.r.l.r.r.r.l.l.r.ok :=
  Work.join start.l.l.r.l.r.l.l.r.r.l.r.r.r.l.l.r (by decide +kernel) part_llrlrllrrlrrrllrl part_llrlrllrrlrrrllrr

theorem part_llrlrllrrlrrrll : start.l.l.r.l.r.l.l.r.r.l.r.r.r.l.l.ok :=
  Work.join start.l.l.r.l.r.l.l.r.r.l.r.r.r.l.l (by decide +kernel) part_llrlrllrrlrrrlll part_llrlrllrrlrrrllr

theorem part_llrlrllrrlrrrlr : start.l.l.r.l.r.l.l.r.r.l.r.r.r.l.r.ok := by
  apply Work.checked _ 0x1f71c379e1e386e39e00f9e0e781d73398f61c738037b8f01e71c379c7b0d8738f61b000f47ce3701fc607d9c3f0d81dc71b36399b01bcc7660f3639c366c6d3601fa3e078fb00f31f1b1b31e363c680f71b0eec3701e71b87336399cc003e9f338187e60bf3d81cf037c678c78e3c603dd86ec0fb0dd80771c78d398f19e3403c9be33c07e8f6073ec03a7c66e31e33c6000
  decide +kernel

theorem part_llrlrllrrlrrrl : start.l.l.r.l.r.l.l.r.r.l.r.r.r.l.ok :=
  Work.join start.l.l.r.l.r.l.l.r.r.l.r.r.r.l (by decide +kernel) part_llrlrllrrlrrrll part_llrlrllrrlrrrlr

theorem part_llrlrllrrlrrrr : start.l.l.r.l.r.l.l.r.r.l.r.r.r.r.ok := by
  apply Work.checked _ 0x1f4f9c7022fa7b2117a2e9e4765b3818f93b30ece1e83e07b387a1b9cc1e303e81f3767031f31c7270799b47330ecc75a6c07a7903e8f270cecce731b61b07671cd8da360766c6cd360eb476074ec8ecc7007a0
  decide +kernel

theorem part_llrlrllrrlrrr : start.l.l.r.l.r.l.l.r.r.l.r.r.r.ok :=
  Work.join start.l.l.r.l.r.l.l.r.r.l.r.r.r (by decide +kernel) part_llrlrllrrlrrrl part_llrlrllrrlrrrr

theorem part_llrlrllrrlrr : start.l.l.r.l.r.l.l.r.r.l.r.r.ok :=
  Work.join start.l.l.r.l.r.l.l.r.r.l.r.r (by decide +kernel) part_llrlrllrrlrrl part_llrlrllrrlrrr

theorem part_llrlrllrrlr : start.l.l.r.l.r.l.l.r.r.l.r.ok :=
  Work.join start.l.l.r.l.r.l.l.r.r.l.r (by decide +kernel) part_llrlrllrrlrl part_llrlrllrrlrr

theorem part_llrlrllrrl : start.l.l.r.l.r.l.l.r.r.l.ok :=
  Work.join start.l.l.r.l.r.l.l.r.r.l (by decide +kernel) part_llrlrllrrll part_llrlrllrrlr

theorem part_llrlrllrrr : start.l.l.r.l.r.l.l.r.r.r.ok := by
  apply Work.checked _ 0x1b3635a99c7386ad98ce639c1366c738e70e71ce08d9b1ce39c39c7609b3639c738738e704359ac6cce4e35a98d6c35a6b474709b363671ce1b4ce39c11ad39c7384d9b1ce39c39c73820
  decide +kernel

theorem part_llrlrllrr : start.l.l.r.l.r.l.l.r.r.ok :=
  Work.join start.l.l.r.l.r.l.l.r.r (by decide +kernel) part_llrlrllrrl part_llrlrllrrr

theorem part_llrlrllr : start.l.l.r.l.r.l.l.r.ok :=
  Work.join start.l.l.r.l.r.l.l.r (by decide +kernel) part_llrlrllrl part_llrlrllrr

theorem part_llrlrll : start.l.l.r.l.r.l.l.ok :=
  Work.join start.l.l.r.l.r.l.l (by decide +kernel) part_llrlrlll part_llrlrllr

theorem part_llrlrlrllll : start.l.l.r.l.r.l.r.l.l.l.l.ok := by
  apply Work.checked _ 0x6b4b5698
  decide +kernel

theorem part_llrlrlrlllrll : start.l.l.r.l.r.l.r.l.l.l.r.l.l.ok := by
  apply Work.checked _ 0x752cb65d4b25d49a365b23565ab64ad315ab529a6cb6668ba4d5b2534e5ad271b1b2d6c4e5ad23619add2a49b2e668ba46ac335a93596ad92b4c5a361356c9d46b2d6a56988
  decide +kernel

theorem part_llrlrlrlllrlrlll : start.l.l.r.l.r.l.r.l.l.l.r.l.r.l.l.l.ok := by
  apply Work.checked _ 0x1b2d598
  decide +kernel

theorem part_llrlrlrlllrlrllrll : start.l.l.r.l.r.l.r.l.l.l.r.l.r.l.l.r.l.l.ok := by
  apply Work.checked _ 0x733639c6c3a8e99356c968e958e71cc6ce369c1b2d9a1ab64d56b48c7334e66c3a8d46ad92d350d6a356c9d5135669ab52cd345a8
  decide +kernel

theorem part_llrlrlrlllrlrllrlr : start.l.l.r.l.r.l.r.l.l.l.r.l.r.l.l.r.l.r.ok := by
  apply Work.checked _ 0x6dce1e7073339c60db98dce0d99b303b1e61b36366c1b335a366c6cd60e91b8db4356c9b18379c3ce0e71a9ce3641b7386e7073339c6079c3ce0d9cc739c0da6c6cd9a1b4d8da66cd81ab64d83a7986b4d9b06cce668e9d60d03a745a6b1ab1d8f30ea3a9c4e745a356c96683669ccd8674cdac626ad98b46ac738d8e71b30d5b236b4746cd9a3aa1d0e669ce361d1d356a88d5b25d274a1ad68db343aa3937514d5aa54db361d9b06b2d9a6a1ba89d63ad0ea391ab4cd96a72a8aea941ad4c374db0ea1d1b4d86db1b986ad98373a30f1b1ad4d89b41acb599a1acd35a969a6c3955ab5a2b230
  decide +kernel

theorem part_llrlrlrlllrlrllrl : start.l.l.r.l.r.l.r.l.l.l.r.l.r.l.l.r.l.ok :=
  Work.join start.l.l.r.l.r.l.r.l.l.l.r.l.r.l.l.r.l (by decide +kernel) part_llrlrlrlllrlrllrll part_llrlrlrlllrlrllrlr

theorem part_llrlrlrlllrlrllrr : start.l.l.r.l.r.l.r.l.l.l.r.l.r.l.l.r.r.ok := by
  apply Work.checked _ 0x6ec6d86b50de2371ab6626d0db98dce0d99ccc1ba6d86d41ce8dad0d99b3a18e6c83599cb34d0e959a6ad98b5a4e94d86d4aad69ad45729a86399ac6f138d9a1d46ad98c8ea569a6cb668b4e53616a6ad928
  decide +kernel

theorem part_llrlrlrlllrlrllr : start.l.l.r.l.r.l.r.l.l.l.r.l.r.l.l.r.ok :=
  Work.join start.l.l.r.l.r.l.r.l.l.l.r.l.r.l.l.r (by decide +kernel) part_llrlrlrlllrlrllrl part_llrlrlrlllrlrllrr

theorem part_llrlrlrlllrlrll : start.l.l.r.l.r.l.r.l.l.l.r.l.r.l.l.ok :=
  Work.join start.l.l.r.l.r.l.r.l.l.l.r.l.r.l.l (by decide +kernel) part_llrlrlrlllrlrlll part_llrlrlrlllrlrllr

theorem part_llrlrlrlllrlrlr : start.l.l.r.l.r.l.r.l.l.l.r.l.r.l.r.ok := by
  apply Work.checked _ 0x74d5ad0cea58d9b1b36366c1d3ad06cb59a3a8ea43a66c756c93a360
  decide +kernel

theorem part_llrlrlrlllrlrl : start.l.l.r.l.r.l.r.l.l.l.r.l.r.l.ok :=
  Work.join start.l.l.r.l.r.l.r.l.l.l.r.l.r.l (by decide +kernel) part_llrlrlrlllrlrll part_llrlrlrlllrlrlr

theorem part_llrlrlrlllrlrrll : start.l.l.r.l.r.l.r.l.l.l.r.l.r.r.l.l.ok := by
  apply Work.checked _ 0x6ad64ad4d35a5699b362d35a53616b49ab5929b0
  decide +kernel

theorem part_llrlrlrlllrlrrlrlll : start.l.l.r.l.r.l.r.l.l.l.r.l.r.r.l.r.l.l.l.ok := by
  apply Work.checked _ 0x1b3636c6d0e6c6d36c0e71b1ce360e66cd1ad9586d64e366c36738ad941b0d9c6d31b36369c1b2d9a1b2d9355ad230d99a6d38d8751ad26cb64b439c6d368738d9b41ce398e71ce06e7136b2366c366ad3650db26e711b361ba4cd9ab40d5b26b41b3636c6d0e6c6d368399b1ce360e669b5938d86cd354d9b1ab50686d368d8da6d1b4c356c8d74a99b35b15d28c4e669b4e361d1c83565ab64ad4d0d66ae9552b1a6b64ba4e94d715d29a99ce2e4d94d68d456b95528d61d0
  decide +kernel

theorem part_llrlrlrlllrlrrlrllrl : start.l.l.r.l.r.l.r.l.l.l.r.l.r.r.l.r.l.l.r.l.ok := by
  apply Work.checked _ 0x1b3372668b5d524d5b25d236732e46d1ad2b5351b363639c56b4a6b41ad51ad549b8ae53533569b29ad1a8a36752a36a6e46c736c8d86b51b65728cdb3651d09b34dac9d1b0ce5e5491b36363996c9ce29b34366c71b3996c8d9b036572c35a65b34b51366ad1b46b2b351b363639c56b29ad06b546b5521d2b3a55a5ad2ba5358c5752835a8
  decide +kernel

theorem part_llrlrlrlllrlrrlrllrrl : start.l.l.r.l.r.l.r.l.l.l.r.l.r.r.l.r.l.l.r.r.l.ok := by
  apply Work.checked _ 0x1ccb712d356c94d8dc5b271a9ccce718b46b0
  decide +kernel

theorem part_llrlrlrlllrlrrlrllrrrl : start.l.l.r.l.r.l.r.l.l.l.r.l.r.r.l.r.l.l.r.r.r.l.ok := by
  apply Work.checked _ 0x6e39c36738366e1cd839c6c6d4dce2366c1ce36366d91b3606e2d939720e71b361ce39b0738e70dc7381b36c8d9b0dae26d691b360e6c6d86e7136b62366c0d9a738d873036a6e711b66c4db3621b36a36ce26d9b106b46d693748d59ccb64366cd8ad69436ce26d691b361b39c5b26cd8a0d6b06e7136cd88d96b49ba437389b9c46d9b1365ad20d99b30d9ce2e4d7147546d33996c9ce2d0d6b4ad060
  decide +kernel

theorem part_llrlrlrlllrlrrlrllrrrr : start.l.l.r.l.r.l.r.l.l.l.r.l.r.r.l.r.l.l.r.r.r.r.ok := by
  apply Work.checked _ 0x738d9b0e71cd8371ce1b8dc0d9b51b361b5c4dad2366c1cd8db0dce26d711b3606cb53716c839c6d937388738d9b641ce398e71ce06e7136b2366c399ab5399436a6e7186cd86e938d9ab0356c9ad037389b66c46cb5a4dd21b9937388db3626cb5a41b3391b39c5c9ae28ea8da6732d939c5c86b5a56a0e86d9b136b48e636cd89b5b11ba4c365b235d2a66cd6c574a310
  decide +kernel

theorem part_llrlrlrlllrlrrlrllrrr : start.l.l.r.l.r.l.r.l.l.l.r.l.r.r.l.r.l.l.r.r.r.ok :=
  Work.join start.l.l.r.l.r.l.r.l.l.l.r.l.r.r.l.r.l.l.r.r.r (by decide +kernel) part_llrlrlrlllrlrrlrllrrrl part_llrlrlrlllrlrrlrllrrrr

theorem part_llrlrlrlllrlrrlrllrr : start.l.l.r.l.r.l.r.l.l.l.r.l.r.r.l.r.l.l.r.r.ok :=
  Work.join start.l.l.r.l.r.l.r.l.l.l.r.l.r.r.l.r.l.l.r.r (by decide +kernel) part_llrlrlrlllrlrrlrllrrl part_llrlrlrlllrlrrlrllrrr

theorem part_llrlrlrlllrlrrlrllr : start.l.l.r.l.r.l.r.l.l.l.r.l.r.r.l.r.l.l.r.ok :=
  Work.join start.l.l.r.l.r.l.r.l.l.l.r.l.r.r.l.r.l.l.r (by decide +kernel) part_llrlrlrlllrlrrlrllrl part_llrlrlrlllrlrrlrllrr

theorem part_llrlrlrlllrlrrlrll : start.l.l.r.l.r.l.r.l.l.l.r.l.r.r.l.r.l.l.ok :=
  Work.join start.l.l.r.l.r.l.r.l.l.l.r.l.r.r.l.r.l.l (by decide +kernel) part_llrlrlrlllrlrrlrlll part_llrlrlrlllrlrrlrllr

theorem part_llrlrlrlllrlrrlrlrll : start.l.l.r.l.r.l.r.l.l.l.r.l.r.r.l.r.l.r.l.l.ok := by
  apply Work.checked _ 0x1b368d9b8359ac73a1b358e7035b26ae643669b368746d68e8db34743a0e6cd86d9b073398d64d9cc6cd21cd9a36cd8355ac86ce6730e6cd835a67334d435a9b584399a6d4e8d8674b6cac626cb662d691ad35a355ca6a366c6cd360d6aa356b24d5a67334d5450e6c7361ad8d670d69b3581b3366c39c69ce3981b368d9b8365b30d69b361d61b4d9b0db341cba606d9b0eb60d9b1b3626cd8d96c83b361db06cd34d9b1ab036cd86d9b06ce6359366c6cb506d68ecd0d5aa06cdb23639b1b930d5b236ab651d1b3668f2a1d0dc99b1b64da361d1d2db2b188d9b1b36361b36366c6c1ad2cd9a5aa1ad33669aa26cd8d69366c6cd3435aa36a90359d52a69ab64ba4e94d65b34d15d4a350
  decide +kernel

theorem part_llrlrlrlllrlrrlrlrlr : start.l.l.r.l.r.l.r.l.l.l.r.l.r.r.l.r.l.r.l.r.ok := by
  apply Work.checked _ 0x6ec78738d68dc6b40de70f3839c6b1ce35a03ce1dc1b9c3ce078da366d46cd839d1cd8db0399a738d86c1e70f3839ce1ce70369b46cd9a1b4da3699b3606ad98d80e71e6b473681bb878738d68dc6b4078e3ce1dc0e74738d8738e71b0738e639c738343ce1dc1b9c37381d368d9b46cd83a7473636c0e669ce361b803c786cb9986b335a6a31d8ec3a8ea647334e71b0b4d5b258738e719ce30e5a6c9ae4d91d48ee1d86cb9986cb668b0e71cc738e70746ad929b34d9b0b40
  decide +kernel

theorem part_llrlrlrlllrlrrlrlrl : start.l.l.r.l.r.l.r.l.l.l.r.l.r.r.l.r.l.r.l.ok :=
  Work.join start.l.l.r.l.r.l.r.l.l.l.r.l.r.r.l.r.l.r.l (by decide +kernel) part_llrlrlrlllrlrrlrlrll part_llrlrlrlllrlrrlrlrlr

theorem part_llrlrlrlllrlrrlrlrrll : start.l.l.r.l.r.l.r.l.l.l.r.l.r.r.l.r.l.r.r.l.l.ok := by
  apply Work.checked _ 0x6cce71b0b5d49356cc5d2366b46cd9a19d26b2da6a28d9d4a8e71b1b8e1d1b5a336d1c27334e71b0b975311b66c36cd8356c8d744d9ad1cd9a19d21ad2b5356b15d4a0
  decide +kernel

theorem part_llrlrlrlllrlrrlrlrrlrl : start.l.l.r.l.r.l.r.l.l.l.r.l.r.r.l.r.l.r.r.l.r.l.ok := by
  apply Work.checked _ 0x7638dc73873868e6e61e1b8d8da6c3731e3607b361da0366e26e473c39c39c7383c707368da6d839c6cda0d9ce1b351b370d9b03c71b3668db3600e7386e1b8d8dc6c1cd8d9b360e66d836d19b363a0738da9b710e71b37330399a738d8366cd86b657287372366c366cd5074ba981b35a8db4366c6d26cd8d90e6b47686b4cd69a0db1b2d91b35b21b3635a4d9b1ad21b356a39ad4356a80
  decide +kernel

theorem part_llrlrlrlllrlrrlrlrrlrr : start.l.l.r.l.r.l.r.l.l.l.r.l.r.r.l.r.l.r.r.l.r.r.ok := by
  apply Work.checked _ 0x6cd7236d0e71ce1ce39c1ce0f1b46d8db0738dc6d06d8dc369a36c6c6d36078e39b346d9b00e71ce31b8e71878db0e7439e1cda0ec7606d368e9c6ce0da6d1b639c0d9a9a6e358d60ed8761b4d4d9ad00e71b36c8738e6d41b34e71b06cd9b0daae50e791b361b366a8397521b3732372639ba1b64dd20d96cc35ad51d1b3668ecac1d06cd8d96c8d9b2d90d9ad1ad26cd8d690db1ab51b35a86ad64366c6ccd91b36365b21ab53359a9aa1ad34d9a6ac20
  decide +kernel

theorem part_llrlrlrlllrlrrlrlrrlr : start.l.l.r.l.r.l.r.l.l.l.r.l.r.r.l.r.l.r.r.l.r.ok :=
  Work.join start.l.l.r.l.r.l.r.l.l.l.r.l.r.r.l.r.l.r.r.l.r (by decide +kernel) part_llrlrlrlllrlrrlrlrrlrl part_llrlrlrlllrlrrlrlrrlrr

theorem part_llrlrlrlllrlrrlrlrrl : start.l.l.r.l.r.l.r.l.l.l.r.l.r.r.l.r.l.r.r.l.ok :=
  Work.join start.l.l.r.l.r.l.r.l.l.l.r.l.r.r.l.r.l.r.r.l (by decide +kernel) part_llrlrlrlllrlrrlrlrrll part_llrlrlrlllrlrrlrlrrlr

theorem part_llrlrlrlllrlrrlrlrrr : start.l.l.r.l.r.l.r.l.l.l.r.l.r.r.l.r.l.r.r.r.ok := by
  apply Work.checked _ 0x1f63b039c79cd1b680e5e38738e5cc371cb90dc5ce26cb9c41e38ee1d839c738d8738e71b0738e639c73820fb1e07d8ec079366b91b686b4dc4da6e20e5d8f0738e71c371ce30e71ce1ce39c103ce70e6e0738dc4e71b88d97334472e71b1b8d839a6c9ce8e647521cdc39b8365ccd0d99b316371cc6e39c1d46ad92876e1b60e71c9ce391ce3639c708ee36366c1ce37139c6e2365ccd10db1e1ce3639c7306e3392e46ce70e738365b343667338580
  decide +kernel

theorem part_llrlrlrlllrlrrlrlrr : start.l.l.r.l.r.l.r.l.l.l.r.l.r.r.l.r.l.r.r.ok :=
  Work.join start.l.l.r.l.r.l.r.l.l.l.r.l.r.r.l.r.l.r.r (by decide +kernel) part_llrlrlrlllrlrrlrlrrl part_llrlrlrlllrlrrlrlrrr

theorem part_llrlrlrlllrlrrlrlr : start.l.l.r.l.r.l.r.l.l.l.r.l.r.r.l.r.l.r.ok :=
  Work.join start.l.l.r.l.r.l.r.l.l.l.r.l.r.r.l.r.l.r (by decide +kernel) part_llrlrlrlllrlrrlrlrl part_llrlrlrlllrlrrlrlrr

theorem part_llrlrlrlllrlrrlrl : start.l.l.r.l.r.l.r.l.l.l.r.l.r.r.l.r.l.ok :=
  Work.join start.l.l.r.l.r.l.r.l.l.l.r.l.r.r.l.r.l (by decide +kernel) part_llrlrlrlllrlrrlrll part_llrlrlrlllrlrrlrlr

theorem part_llrlrlrlllrlrrlrrll : start.l.l.r.l.r.l.r.l.l.l.r.l.r.r.l.r.r.l.l.ok := by
  apply Work.checked _ 0x1ce3639c730d5a8d6b531365b345a3a95a3671b4c6cd8da6d06cb99a1b35a3366b46d431ccd8e71b0ea3a9d511b2d98ba4ea50d6a355b354c4
  decide +kernel

theorem part_llrlrlrlllrlrrlrrlr : start.l.l.r.l.r.l.r.l.l.l.r.l.r.r.l.r.r.l.r.ok := by
  apply Work.checked _ 0x73637389b5c439c6e713738839c6c738e60dd266cd86cdc57286d93748d9b0d9ccad941ad90d9c6da4e1b3636b626e906cce6686cd68cd9b346e5430dd266c6d69368d8751ae926cb668ba439c6d4dce21ce366d41ce398e71ce06e7136c8d9b0e66ad4e650da9b9c46cd86d6938d9b03599b2c1cd8dce26d6c439b1b9c4dce20e71b1ce360dd266cd86cd95a86d93748d9b0d9ce2b6506c1b66c4dad2398db3626d9b11ae938365b235ad2a66cd715ad28c4da66c6d6936361d46b920d596ad92b5343566ab5a5652b51a6ad92e93a53715ca6a6732e4dc535a35515ab95528d61d0
  decide +kernel

theorem part_llrlrlrlllrlrrlrrl : start.l.l.r.l.r.l.r.l.l.l.r.l.r.r.l.r.r.l.ok :=
  Work.join start.l.l.r.l.r.l.r.l.l.l.r.l.r.r.l.r.r.l (by decide +kernel) part_llrlrlrlllrlrrlrrll part_llrlrlrlllrlrrlrrlr

theorem part_llrlrlrlllrlrrlrrrl : start.l.l.r.l.r.l.r.l.l.l.r.l.r.r.l.r.r.r.l.ok := by
  apply Work.checked _ 0x1b73879c1ce3639c6b036e70dce0d9a733603cc79c1b3639cc1b36366b0da6c6cd9a0ea474e8da6b436666ccda18379c3b839c6b1ce35a06dce1e70738d8e71b01e70f3839ce1b9c0da6d1ccd9b06d368da71b3606cb66383b1e61b36367306cd8d6b0da6c6cd60e980e9d85ad272c752b1d8ec36a366cc4e9d85a365b3169d28356c9732e7189d2d691b36359a366c73398355ad30d56b493669a9b34d5a1474acd56ad25686ccd9b0e8e9c69b63a3986365b3174bac62369ce3986ce71ce06cd35399a6a1b35366b431b36399a367334356b2356a4365b316b49d4a6b353535a6b1b2a8ad56ac941ab560
  decide +kernel

theorem part_llrlrlrlllrlrrlrrrrll : start.l.l.r.l.r.l.r.l.l.l.r.l.r.r.l.r.r.r.r.l.l.ok := by
  apply Work.checked _ 0x1ab36a9534d5b25d274a6b4b5a68aea51a8
  decide +kernel

theorem part_llrlrlrlllrlrrlrrrrlrl : start.l.l.r.l.r.l.r.l.l.l.r.l.r.r.l.r.r.r.r.l.r.l.ok := by
  apply Work.checked _ 0x1ce39c6371ce30e7873721cf0e70763c0db1b46d8d71c1b8da36c74e06d3536369ac6b0768ec366a6cd680e74736361ce39c6c1b64da3639b474c36b47681d38e70dc59a8da7386b8e358365ab30db34766c1aad640e6d4731cd8db2741ab646b5aa3a366cd1d9583a1b64e3636c9b646c3a8ea5b656311b363666cc366c6cb660d5a99b2d4d50d69a6cd3561366c6ad46cd8d99a86ad591ab5920
  decide +kernel

theorem part_llrlrlrlllrlrrlrrrrlrr : start.l.l.r.l.r.l.r.l.l.l.r.l.r.r.l.r.r.r.r.l.r.r.ok := by
  apply Work.checked _ 0x73c39b1b0e71ce360da9b46c78da3a61d68ec0e9b1ce1b8b8d6586d39b0d71c738b81b2d5986d9a3b360d56b48369b46d4e366c1d368e6d46d81b34da66c369b506ae358d8ec71ae1acac3a8d6a6d68437266c6cdc8d8747952db2b5189b2d9a2d691b398d66aa366c6ccd60d5ab2355ad24e669a9b363556850
  decide +kernel

theorem part_llrlrlrlllrlrrlrrrrlr : start.l.l.r.l.r.l.r.l.l.l.r.l.r.r.l.r.r.r.r.l.r.ok :=
  Work.join start.l.l.r.l.r.l.r.l.l.l.r.l.r.r.l.r.r.r.r.l.r (by decide +kernel) part_llrlrlrlllrlrrlrrrrlrl part_llrlrlrlllrlrrlrrrrlrr

theorem part_llrlrlrlllrlrrlrrrrl : start.l.l.r.l.r.l.r.l.l.l.r.l.r.r.l.r.r.r.r.l.ok :=
  Work.join start.l.l.r.l.r.l.r.l.l.l.r.l.r.r.l.r.r.r.r.l (by decide +kernel) part_llrlrlrlllrlrrlrrrrll part_llrlrlrlllrlrrlrrrrlr

theorem part_llrlrlrlllrlrrlrrrrr : start.l.l.r.l.r.l.r.l.l.l.r.l.r.r.l.r.r.r.r.r.ok := by
  apply Work.checked _ 0x7c3c3b3c7839cf00de70ee0e71ad1ce35a03ce1dc1e70ee07370d9a6d4d839c733668365b2732d9079c3ce0dce1b9c0dc6d873366c1b8dc3671b3606cb66883979ce1b701f0f0ecd68d9cd01e38ec760e71cce61ce39730738b9937173883ce1dc1e70f381cdc366d46cd839e1cd8db0399b1ce361c0396ccd9a1b3634e6c6a31d8f0d6a3599b3311ccd8dc6c2d4d96cd168771b1b39839c6c9ce3647523c71b3399a1b334d9a6a30dc731b39c1d46ad929ccd39c6c2d40
  decide +kernel

theorem part_llrlrlrlllrlrrlrrrr : start.l.l.r.l.r.l.r.l.l.l.r.l.r.r.l.r.r.r.r.ok :=
  Work.join start.l.l.r.l.r.l.r.l.l.l.r.l.r.r.l.r.r.r.r (by decide +kernel) part_llrlrlrlllrlrrlrrrrl part_llrlrlrlllrlrrlrrrrr

theorem part_llrlrlrlllrlrrlrrr : start.l.l.r.l.r.l.r.l.l.l.r.l.r.r.l.r.r.r.ok :=
  Work.join start.l.l.r.l.r.l.r.l.l.l.r.l.r.r.l.r.r.r (by decide +kernel) part_llrlrlrlllrlrrlrrrl part_llrlrlrlllrlrrlrrrr

theorem part_llrlrlrlllrlrrlrr : start.l.l.r.l.r.l.r.l.l.l.r.l.r.r.l.r.r.ok :=
  Work.join start.l.l.r.l.r.l.r.l.l.l.r.l.r.r.l.r.r (by decide +kernel) part_llrlrlrlllrlrrlrrl part_llrlrlrlllrlrrlrrr

theorem part_llrlrlrlllrlrrlr : start.l.l.r.l.r.l.r.l.l.l.r.l.r.r.l.r.ok :=
  Work.join start.l.l.r.l.r.l.r.l.l.l.r.l.r.r.l.r (by decide +kernel) part_llrlrlrlllrlrrlrl part_llrlrlrlllrlrrlrr

theorem part_llrlrlrlllrlrrl : start.l.l.r.l.r.l.r.l.l.l.r.l.r.r.l.ok :=
  Work.join start.l.l.r.l.r.l.r.l.l.l.r.l.r.r.l (by decide +kernel) part_llrlrlrlllrlrrll part_llrlrlrlllrlrrlr

theorem part_llrlrlrlllrlrrr : start.l.l.r.l.r.l.r.l.l.l.r.l.r.r.r.ok := by
  apply Work.checked _ 0x6bc78366c73639b035789ac6d4d6961b2d91b2e59a35a8378e1cce6c6d81b369d85ad23678e2d9d10e5c8dc9b1b35a586cb640d69ccd39c6c2756c91d31ad39c731ce39c13a7334e71b08eb2740
  decide +kernel

theorem part_llrlrlrlllrlrr : start.l.l.r.l.r.l.r.l.l.l.r.l.r.r.ok :=
  Work.join start.l.l.r.l.r.l.r.l.l.l.r.l.r.r (by decide +kernel) part_llrlrlrlllrlrrl part_llrlrlrlllrlrrr

theorem part_llrlrlrlllrlr : start.l.l.r.l.r.l.r.l.l.l.r.l.r.ok :=
  Work.join start.l.l.r.l.r.l.r.l.l.l.r.l.r (by decide +kernel) part_llrlrlrlllrlrl part_llrlrlrlllrlrr

theorem part_llrlrlrlllrl : start.l.l.r.l.r.l.r.l.l.l.r.l.ok :=
  Work.join start.l.l.r.l.r.l.r.l.l.l.r.l (by decide +kernel) part_llrlrlrlllrll part_llrlrlrlllrlr

theorem part_llrlrlrlllrrl : start.l.l.r.l.r.l.r.l.l.l.r.r.l.ok := by
  apply Work.checked _ 0x1ab64ea3596ad92b4935ad48
  decide +kernel

theorem part_llrlrlrlllrrrl : start.l.l.r.l.r.l.r.l.l.l.r.r.r.l.ok := by
  apply Work.checked _ 0x6cd366c3666cd0d69ccd617529a9d2b1d38d6373a271ba4d0d6a365b31d44d69cb6174a356b256a1d0
  decide +kernel

theorem part_llrlrlrlllrrrrll : start.l.l.r.l.r.l.r.l.l.l.r.r.r.r.l.l.ok := by
  apply Work.checked _ 0x1ab564
  decide +kernel

theorem part_llrlrlrlllrrrrlrll : start.l.l.r.l.r.l.r.l.l.l.r.r.r.r.l.r.l.l.ok := by
  apply Work.checked _ 0x738d8dc9c6d30d5b235a99b358c4d9a733619ad2356c95a366d1b5a4d86cd8dae26d6906cd399a1b35a3366cd1ae543a1ce363671cc356c8d5ad4c46cb99a2e9356a50d6a355b3a54c4d5b2569a6cd399a2da4d6a53585ad48
  decide +kernel

theorem part_llrlrlrlllrrrrlrlrl : start.l.l.r.l.r.l.r.l.l.l.r.r.r.r.l.r.l.r.l.ok := by
  apply Work.checked _ 0x1b6c6e61ab668374e8e0f1b1b339989b6a436e70dce0d9a733606db1b986ad9074ec35a6cd8366746cd8d68639c6cb6620d669e2d34d8366b2d69a8ae51b274ba934d9a6b1b3635a1c66ad64a3672a1ad0
  decide +kernel

theorem part_llrlrlrlllrrrrlrlrrl : start.l.l.r.l.r.l.r.l.l.l.r.r.r.r.l.r.l.r.r.l.ok := by
  apply Work.checked _ 0x6d36366cd0da6d1e4cd9b0356c9ab43959a6e2cd4d85ab5a235b25ab649b34d5a366c6b43a390d6a569ab4b56a68aea50dc6d1b372366c1e368e6d46d06cd37266c36a6d606ae358d8ec71b386b2cd0d6a35a9b5a1c1b4d8d9b34369b473366c0d5b26ad439599b2cd4d16ad486cb662d724d6c94e66a72ac73398d95a6a8719aab5a928355b330
  decide +kernel

theorem part_llrlrlrlllrrrrlrlrrr : start.l.l.r.l.r.l.r.l.l.l.r.r.r.r.l.r.l.r.r.r.ok := by
  apply Work.checked _ 0x1bce1e70738da68e71b36036e70dce0e66c738d80f31e706e637381b636c36c6d0dc6d86d8da0d6b074ec369cd8369c6d1b4d8d6b060de70ee0e71cd8738f1b01b73879c1ce3639c6b01e70f38373879c0dc6d86e4d8db06e370da9b1b93606acd96a0f31e7073639cc1b636366b0db1b61b366835a903b1e16ad6626e8b91ad4ac78e356a35a66cd313b1d85ab648d96cd169d4a0
  decide +kernel

theorem part_llrlrlrlllrrrrlrlrr : start.l.l.r.l.r.l.r.l.l.l.r.r.r.r.l.r.l.r.r.ok :=
  Work.join start.l.l.r.l.r.l.r.l.l.l.r.r.r.r.l.r.l.r.r (by decide +kernel) part_llrlrlrlllrrrrlrlrrl part_llrlrlrlllrrrrlrlrrr

theorem part_llrlrlrlllrrrrlrlr : start.l.l.r.l.r.l.r.l.l.l.r.r.r.r.l.r.l.r.ok :=
  Work.join start.l.l.r.l.r.l.r.l.l.l.r.r.r.r.l.r.l.r (by decide +kernel) part_llrlrlrlllrrrrlrlrl part_llrlrlrlllrrrrlrlrr

theorem part_llrlrlrlllrrrrlrl : start.l.l.r.l.r.l.r.l.l.l.r.r.r.r.l.r.l.ok :=
  Work.join start.l.l.r.l.r.l.r.l.l.l.r.r.r.r.l.r.l (by decide +kernel) part_llrlrlrlllrrrrlrll part_llrlrlrlllrrrrlrlr

theorem part_llrlrlrlllrrrrlrr : start.l.l.r.l.r.l.r.l.l.l.r.r.r.r.l.r.r.ok := by
  apply Work.checked _ 0x1b731b9c1b2d9a0dd36c36a0e746e86cd3699cc27356c90db9c3738399b1ce3581b731b9c1b2d9a0763cc3b1b60da6c6cc6d8da369c1ad0dd1b86cce6620d5a69ba2e934d60d9a6733636a19d29b6a51b2733635ad0d9cc6cd683a4d5b25d48da6b2d66a28d67552a1ad0de271b4d1ba761d0da36ad49b06ad91b34cd9d4a9a88d96cd169d4a6c7334e71b0e35a4d5b258d616b526cb56628
  decide +kernel

theorem part_llrlrlrlllrrrrlr : start.l.l.r.l.r.l.r.l.l.l.r.r.r.r.l.r.ok :=
  Work.join start.l.l.r.l.r.l.r.l.l.l.r.r.r.r.l.r (by decide +kernel) part_llrlrlrlllrrrrlrl part_llrlrlrlllrrrrlrr

theorem part_llrlrlrlllrrrrl : start.l.l.r.l.r.l.r.l.l.l.r.r.r.r.l.ok :=
  Work.join start.l.l.r.l.r.l.r.l.l.l.r.r.r.r.l (by decide +kernel) part_llrlrlrlllrrrrll part_llrlrlrlllrrrrlr

theorem part_llrlrlrlllrrrrr : start.l.l.r.l.r.l.r.l.l.l.r.r.r.r.r.ok := by
  apply Work.checked _ 0x6b63a760e356c96366c763b06b6369cd81b3371668d5b2356a43d49c6c765b313d2360
  decide +kernel

theorem part_llrlrlrlllrrrr : start.l.l.r.l.r.l.r.l.l.l.r.r.r.r.ok :=
  Work.join start.l.l.r.l.r.l.r.l.l.l.r.r.r.r (by decide +kernel) part_llrlrlrlllrrrrl part_llrlrlrlllrrrrr

theorem part_llrlrlrlllrrr : start.l.l.r.l.r.l.r.l.l.l.r.r.r.ok :=
  Work.join start.l.l.r.l.r.l.r.l.l.l.r.r.r (by decide +kernel) part_llrlrlrlllrrrl part_llrlrlrlllrrrr

theorem part_llrlrlrlllrr : start.l.l.r.l.r.l.r.l.l.l.r.r.ok :=
  Work.join start.l.l.r.l.r.l.r.l.l.l.r.r (by decide +kernel) part_llrlrlrlllrrl part_llrlrlrlllrrr

theorem part_llrlrlrlllr : start.l.l.r.l.r.l.r.l.l.l.r.ok :=
  Work.join start.l.l.r.l.r.l.r.l.l.l.r (by decide +kernel) part_llrlrlrlllrl part_llrlrlrlllrr

theorem part_llrlrlrlll : start.l.l.r.l.r.l.r.l.l.l.ok :=
  Work.join start.l.l.r.l.r.l.r.l.l.l (by decide +kernel) part_llrlrlrllll part_llrlrlrlllr

theorem part_llrlrlrllr : start.l.l.r.l.r.l.r.l.l.r.ok := by
  apply Work.checked _ 0x1d335b18e70d69d49b36347360
  decide +kernel

theorem part_llrlrlrll : start.l.l.r.l.r.l.r.l.l.ok :=
  Work.join start.l.l.r.l.r.l.r.l.l (by decide +kernel) part_llrlrlrlll part_llrlrlrllr

theorem part_llrlrlrlrll : start.l.l.r.l.r.l.r.l.r.l.l.ok := by
  apply Work.checked _ 0x74ad2d5ad2575298
  decide +kernel

theorem part_llrlrlrlrlrlllll : start.l.l.r.l.r.l.r.l.r.l.r.l.l.l.l.l.ok := by
  apply Work.checked _ 0x74
  decide +kernel
