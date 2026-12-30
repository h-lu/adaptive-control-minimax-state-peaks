module

public import PeakReview.Proofs.MixZ16.Part0015

/-! Mixed root zero, proposed leaf ranks 15020420 through 15042717. Every instruction is checked by kernel reduction. -/

@[expose] public section

namespace StatePeaks.Proof.Mesh.Fast.M0

set_option maxHeartbeats 40000000
set_option maxRecDepth 32768

theorem part_lllllrrrrlrrrrrlllllllrr : start.l.l.l.l.l.r.r.r.r.l.r.r.r.r.r.l.l.l.l.l.l.l.r.r.ok := by
  apply Work.checked _ 0x6ada6d1ce1b8dc39c0dc6c6cd698d9b30356d3639c371b1ce06cd8d8d9ab1b3580d99ad1b4dc1ad33670d69b1ad8d81b4d8d9b1ad81b38d9b0d69cd835a6c6cd86b4d68d9b1ad0369b46b635b00eb64738d8da6c6e361b368d6d01d6e2366c6c6b4d68e71b0d9ad1b4da01bc370dc70d999b8d8dc0d69ad1b36366c0f1e1ce1ce3706ce3639c6c7381b3698d9b30d9b31b369803cd8dc366c1ad9b31b3607671cc6cd8396cd636c06cd8d8e5c9b46b63686b9368d69b40e66d360d9b1b872d35a366c6b43969ad1b3639681b38db1b601d99a35ad8db0d9c0e66c6ce68d730d9cd1ad81b36366c73603b38d91b3369b1b361ad8d81b36398d9a6cd87339c1b3936730e69cd80d9b1ce1b35a8d9b400
  decide +kernel

theorem part_lllllrrrrlrrrrrlllllllr : start.l.l.l.l.l.r.r.r.r.l.r.r.r.r.r.l.l.l.l.l.l.l.r.ok :=
  Work.join start.l.l.l.l.l.r.r.r.r.l.r.r.r.r.r.l.l.l.l.l.l.l.r (by decide +kernel) part_lllllrrrrlrrrrrlllllllrl part_lllllrrrrlrrrrrlllllllrr

theorem part_lllllrrrrlrrrrrlllllll : start.l.l.l.l.l.r.r.r.r.l.r.r.r.r.r.l.l.l.l.l.l.l.ok :=
  Work.join start.l.l.l.l.l.r.r.r.r.l.r.r.r.r.r.l.l.l.l.l.l.l (by decide +kernel) part_lllllrrrrlrrrrrllllllll part_lllllrrrrlrrrrrlllllllr

theorem part_lllllrrrrlrrrrrllllllrl : start.l.l.l.l.l.r.r.r.r.l.r.r.r.r.r.l.l.l.l.l.l.r.l.ok := by
  apply Work.checked _ 0x6dc6c4cd9b16d3631ccb6710e6738e709e46d36335a6b4636716d36303cc99b2d9c4d6a1b71c4cd996cd89ab6640
  decide +kernel

theorem part_lllllrrrrlrrrrrllllllrrl : start.l.l.l.l.l.r.r.r.r.l.r.r.r.r.r.l.l.l.l.l.l.r.r.l.ok := by
  apply Work.checked _ 0x7333671b0d68d9b1ad86cd60d9c71ce368e706b586ce636730d66cd0359ad1ad86cd8d6c1b34e66c35b0d69ad1b360396b358d6c1d33669ccd86cd81ad38d9b1b0d6b1b1b358d6c03671ad1b4e8d6c1b38d9b06d3635a6c1ce35b0d9cc366c6b91cce68366c6cd8366c6b61b63606cd366c366b0d9b1b360da6731b4cda61acd9a1b36366c06b64e8d69b46cd60e5ce31b46ce6366c366c0d9ac6b61b3635b06cd8e66c35b0d69b1b3600
  decide +kernel

theorem part_lllllrrrrlrrrrrllllllrrr : start.l.l.l.l.l.r.r.r.r.l.r.r.r.r.r.l.l.l.l.l.l.r.r.r.ok := by
  apply Work.checked _ 0x6e71c6ce0d69ad0d5ce39c39b86e06ccd9d31b3980da6c74e8672e39c366731d339839c7380f46b4d70768d73398e66c073398d399a6cce670738e700f3346d361dc71cc36b63606d3a39d0cd99d33a63a67306e36076399b0f19e384eb46d9b1b06da6d1b4d839c6e00
  decide +kernel

theorem part_lllllrrrrlrrrrrllllllrr : start.l.l.l.l.l.r.r.r.r.l.r.r.r.r.r.l.l.l.l.l.l.r.r.ok :=
  Work.join start.l.l.l.l.l.r.r.r.r.l.r.r.r.r.r.l.l.l.l.l.l.r.r (by decide +kernel) part_lllllrrrrlrrrrrllllllrrl part_lllllrrrrlrrrrrllllllrrr

theorem part_lllllrrrrlrrrrrllllllr : start.l.l.l.l.l.r.r.r.r.l.r.r.r.r.r.l.l.l.l.l.l.r.ok :=
  Work.join start.l.l.l.l.l.r.r.r.r.l.r.r.r.r.r.l.l.l.l.l.l.r (by decide +kernel) part_lllllrrrrlrrrrrllllllrl part_lllllrrrrlrrrrrllllllrr

theorem part_lllllrrrrlrrrrrllllll : start.l.l.l.l.l.r.r.r.r.l.r.r.r.r.r.l.l.l.l.l.l.ok :=
  Work.join start.l.l.l.l.l.r.r.r.r.l.r.r.r.r.r.l.l.l.l.l.l (by decide +kernel) part_lllllrrrrlrrrrrlllllll part_lllllrrrrlrrrrrllllllr

theorem part_lllllrrrrlrrrrrlllllrl : start.l.l.l.l.l.r.r.r.r.l.r.r.r.r.r.l.l.l.l.l.r.l.ok := by
  apply Work.checked _ 0x7b36360f66c6c0f66687b3340f661f304db38d86d86b538d69b361ad4d9ad06cd83666d8db0d0763738ce71c35a0ec6d99ce31b01b5a365a9ad1b3369a35b0d9c0d9b33a5836e3636635a86e66c6b1ad00f31c731b69b43373861d4ecc35b3639c1cc3a791ad9b1ad837301cbc935c8ecc71d98e06d8e8e4d35369b473869ca8d9b1b1b361b38d1b38d3946cd8d9b0d9b0e668d9b1cd873872c0d55b38ccd46cce634d668d6c6e1b3869b63a39300
  decide +kernel

theorem part_lllllrrrrlrrrrrlllllrr : start.l.l.l.l.l.r.r.r.r.l.r.r.r.r.r.l.l.l.l.l.r.r.ok := by
  apply Work.checked _ 0x1f3360f66c7303ac7b340e9ecc136ccd8d6c86d9b1ac6b41ae4e3671b38733661b3366c0d6e271ad35a371b0d9b46cd683669b3601d8dcb663683b1b719ce31ad01b56ccd8365c9ad91b36366366c6d80dab59b0738b64d68d69ad1b361ad8da037334d96cc1b671cc6cb6600d74d1d336cd846b98e9a6e71b086b5c8d7486b636366c36366c6ce1b361b0d9b1b3619b4d8d9b0c3669b361ac6ce36366c399b06cd8d9b0d366c6b46cd86b035b3866cce4c6cd8cd9c73186d9a335b31b0d99b319b36366c300
  decide +kernel

theorem part_lllllrrrrlrrrrrlllllr : start.l.l.l.l.l.r.r.r.r.l.r.r.r.r.r.l.l.l.l.l.r.ok :=
  Work.join start.l.l.l.l.l.r.r.r.r.l.r.r.r.r.r.l.l.l.l.l.r (by decide +kernel) part_lllllrrrrlrrrrrlllllrl part_lllllrrrrlrrrrrlllllrr

theorem part_lllllrrrrlrrrrrlllll : start.l.l.l.l.l.r.r.r.r.l.r.r.r.r.r.l.l.l.l.l.ok :=
  Work.join start.l.l.l.l.l.r.r.r.r.l.r.r.r.r.r.l.l.l.l.l (by decide +kernel) part_lllllrrrrlrrrrrllllll part_lllllrrrrlrrrrrlllllr

theorem part_lllllrrrrlrrrrrllllrll : start.l.l.l.l.l.r.r.r.r.l.r.r.r.r.r.l.l.l.l.r.l.l.ok := by
  apply Work.checked _ 0x1b3366cc6cd60dce0e5e386366c6b636c1b46d38da6d0d83666cd68e69cd0d9ad1b4da06ccdb1b606ce35a9b4da1ad369b40e66d381b3635b0d9b4c6cd698399b360d9ac6b61b35a6366b30738d9b00ed638669ada7438dc91b5a6cd86b360db4e0dad98e8790db1c6cd698d9ad306d9c1b638d9ab1cd583738036c6d8738738c6a6b636c366c39c636719a1ad35b0d56a6ccd60d9b0db1b61ce0db1b61a738c359b1acd986cd86cd8d9b06cd8e6c370d9b181e2ab6c761ce1ac6356a6cd356a1d4e669b2d41b3c1b63c391e2b46b35a68d9ad30d9b60d9b1b3836c6d8738738c03672d3686d5d06ad4d6669b2d439aad680
  decide +kernel

theorem part_lllllrrrrlrrrrrllllrlrl : start.l.l.l.l.l.r.r.r.r.l.r.r.r.r.r.l.l.l.l.r.l.r.l.ok := by
  apply Work.checked _ 0x74b56a6b43cc99b32d9b1357320d6ac74b56a6b40
  decide +kernel

theorem part_lllllrrrrlrrrrrllllrlrrl : start.l.l.l.l.l.r.r.r.r.l.r.r.r.r.r.l.l.l.l.r.l.r.r.l.ok := by
  apply Work.checked _ 0x1ad335a6c35a66b4da0d9b1b360d9b1b360d59ad35a1ab35a6b06cdc1b3639c0d9b1b361ad366c1b38d9c1b36366c366d839c7380d69b1b386b5368db1b06ccd9b06b6368d69ad06b4d8dc6c356a6b46cd8d68366cd835b1ad86cdb01b36366c366b0d9b1b360d9b1b33661b3661b4d8d9b00d699ad3a1d336986cd8d9b06ce36706acd69ac39ab5a0db1e0e71c86b635a366c6b60da35b1ad86d8db0733981ae4e8d69d0d699ad3a0d9b1b360d9b1b360d969ad1b3635b21cb935a39731ae41b36366c1ad368d9b0366c6b61b34d9b0733661b4cda6399d30d9b1b360d9b1b3600
  decide +kernel

theorem part_lllllrrrrlrrrrrllllrlrrr : start.l.l.l.l.l.r.r.r.r.l.r.r.r.r.r.l.l.l.l.r.l.r.r.r.ok := by
  apply Work.checked _ 0x1ad9b4c6cd983670e66cd698d9b306d9c0e6d1ce16cd8d6c6b60e60db38d6c36746d06b4d86ccd9ad1cd39a1b35a369b40e66d8da06d3a369b4335a6d1b398d9b4c1ce3700eb637069d9b31b60f21ce370b5b4da186da6c730d98dada36c369b0766c0e6d1ce16ccd9d31ad83980
  decide +kernel

theorem part_lllllrrrrlrrrrrllllrlrr : start.l.l.l.l.l.r.r.r.r.l.r.r.r.r.r.l.l.l.l.r.l.r.r.ok :=
  Work.join start.l.l.l.l.l.r.r.r.r.l.r.r.r.r.r.l.l.l.l.r.l.r.r (by decide +kernel) part_lllllrrrrlrrrrrllllrlrrl part_lllllrrrrlrrrrrllllrlrrr

theorem part_lllllrrrrlrrrrrllllrlr : start.l.l.l.l.l.r.r.r.r.l.r.r.r.r.r.l.l.l.l.r.l.r.ok :=
  Work.join start.l.l.l.l.l.r.r.r.r.l.r.r.r.r.r.l.l.l.l.r.l.r (by decide +kernel) part_lllllrrrrlrrrrrllllrlrl part_lllllrrrrlrrrrrllllrlrr

theorem part_lllllrrrrlrrrrrllllrl : start.l.l.l.l.l.r.r.r.r.l.r.r.r.r.r.l.l.l.l.r.l.ok :=
  Work.join start.l.l.l.l.l.r.r.r.r.l.r.r.r.r.r.l.l.l.l.r.l (by decide +kernel) part_lllllrrrrlrrrrrllllrll part_lllllrrrrlrrrrrllllrlr

theorem part_lllllrrrrlrrrrrllllrrl : start.l.l.l.l.l.r.r.r.r.l.r.r.r.r.r.l.l.l.l.r.r.l.ok := by
  apply Work.checked _ 0x759c3c363ad1b66c6d076374835e31f23835a78aa7394cd99cc6b986b86d8f0e472b41b8e4d71b4e0e574a366d1ae63a3a4e5340e672cf25a1cd61d5caa35a97520
  decide +kernel

theorem part_lllllrrrrlrrrrrllllrrr : start.l.l.l.l.l.r.r.r.r.l.r.r.r.r.r.l.l.l.l.r.r.r.ok := by
  apply Work.checked _ 0x1d9b1b0ecce60ecd8d8797380eb46d9b1b075a36cd8d9c03b319e631e8f660366c6b47339b06cd636c36707334e946cd35a366c6cd0d99cb46ce39720d9b1b360d6c6b61b360d69b35874d6b41b386d8f0e41da35c6c6ce1b36366c0f1ccd8d68d9c0e71ce1ce1cd39b0e706ccd9b06cda636730d9b1b360738d8e70e6c6d1ce0d9b34366b31b35986cdb006ba4e539a356b46d39c874b66c1cd8ec1b4e391da4ae50eb46ccdb1c1d8e5c86cdc36c36c6c366c6cd8366c6b46cd8371b1b3873361b3639b06cd98db0d9c00d67472e937921b6872cad696a366c6ce19ce331b3398cd9c731836a6b2d4da5ac80
  decide +kernel

theorem part_lllllrrrrlrrrrrllllrr : start.l.l.l.l.l.r.r.r.r.l.r.r.r.r.r.l.l.l.l.r.r.ok :=
  Work.join start.l.l.l.l.l.r.r.r.r.l.r.r.r.r.r.l.l.l.l.r.r (by decide +kernel) part_lllllrrrrlrrrrrllllrrl part_lllllrrrrlrrrrrllllrrr

theorem part_lllllrrrrlrrrrrllllr : start.l.l.l.l.l.r.r.r.r.l.r.r.r.r.r.l.l.l.l.r.ok :=
  Work.join start.l.l.l.l.l.r.r.r.r.l.r.r.r.r.r.l.l.l.l.r (by decide +kernel) part_lllllrrrrlrrrrrllllrl part_lllllrrrrlrrrrrllllrr

theorem part_lllllrrrrlrrrrrllll : start.l.l.l.l.l.r.r.r.r.l.r.r.r.r.r.l.l.l.l.ok :=
  Work.join start.l.l.l.l.l.r.r.r.r.l.r.r.r.r.r.l.l.l.l (by decide +kernel) part_lllllrrrrlrrrrrlllll part_lllllrrrrlrrrrrllllr

theorem part_lllllrrrrlrrrrrlllrllll : start.l.l.l.l.l.r.r.r.r.l.r.r.r.r.r.l.l.l.r.l.l.l.l.ok := by
  apply Work.checked _ 0x6b8da6d0cda6c6cd870d69ad1b366c235a6d1b36366c1b1b36366c366c6cd837381ad35a8da746cda18399b361738d9b0c6b4e8dce11b4da366c6b60cd6c6d86cd8d6c1b435a9ad46cd8da6d0c0d9b1b86c6cd8cd1b363634e71986cd8da3671b0d9b1b1ce30d9b1c738c6cd8e3581b3639c36367198d9c6c6738cc35a6b61b361ccd1b4db0dc3661b36368d6366c6e1b00
  decide +kernel

theorem part_lllllrrrrlrrrrrlllrlllrl : start.l.l.l.l.l.r.r.r.r.l.r.r.r.r.r.l.l.l.r.l.l.l.r.l.ok := by
  apply Work.checked _ 0x1cb66b46c396cd8e0d6c66cd8e1b63366c60dad8e1b5b186b5b18d6cd8c0d6cc71b36366c366c1ad938e6c6cd86c1b3668d8d9ad1b60d9ac71b35a3606b66c6cd86d835ad366c3683699b358da1b4cd9ad1b00
  decide +kernel

theorem part_lllllrrrrlrrrrrlllrlllrr : start.l.l.l.l.l.r.r.r.r.l.r.r.r.r.r.l.l.l.r.l.l.l.r.r.ok := by
  apply Work.checked _ 0x1ad98d68d9cc6ce61b36366c0d6cc6b51b366366cc366c6cd80d9b1ccd86cd9a1ad35a359ad81b363666cc359b360d9b1b361ad35b00db3363666b43666cd81b671b1b3635b06ccd9b01b4e35a6b46cd6835a6d1b36366c359b340366c738ce6731b06cd98d9b0d9b31b36981b33639c673398d8366cc6cd86cd98d9acc0733663666cc366c6cce60d69b46b6366c0d99b386ccd9b06cd8d99b306b635b0d9b1ad806cd69b86cd86ccd8d9c6ce0366b4e70e71ce0d99b46cd8d9b00dc66b4c6b661ad35a366c6cd81ce3366c70d6cc36731b3661b36366c00
  decide +kernel

theorem part_lllllrrrrlrrrrrlllrlllr : start.l.l.l.l.l.r.r.r.r.l.r.r.r.r.r.l.l.l.r.l.l.l.r.ok :=
  Work.join start.l.l.l.l.l.r.r.r.r.l.r.r.r.r.r.l.l.l.r.l.l.l.r (by decide +kernel) part_lllllrrrrlrrrrrlllrlllrl part_lllllrrrrlrrrrrlllrlllrr

theorem part_lllllrrrrlrrrrrlllrlll : start.l.l.l.l.l.r.r.r.r.l.r.r.r.r.r.l.l.l.r.l.l.l.ok :=
  Work.join start.l.l.l.l.l.r.r.r.r.l.r.r.r.r.r.l.l.l.r.l.l.l (by decide +kernel) part_lllllrrrrlrrrrrlllrllll part_lllllrrrrlrrrrrlllrlllr

theorem part_lllllrrrrlrrrrrlllrllr : start.l.l.l.l.l.r.r.r.r.l.r.r.r.r.r.l.l.l.r.l.l.r.ok := by
  apply Work.checked _ 0x1cda3669b360d731b46b4d68d9b1b360399cc71acd68d9ac39c7380dacd686d66b86b36607339c7339c036cb5a61b36366c1b363719b3630d69ae1b36367301b38d9b0d8d69ae46cd399b0738e740735a6cd0d9ce398d9b1ccd80d69c6b935b239c7380396cd8da1ccd9ac6d06d335b18d6c66cd8e06d698dad8e0dc9ada606b64e359b346cd835b31d1b36366c366c0d9b1c6cd8d86cd636366b46b6036cd8da1ad66cd1b41ccda63699b363600d9b1ce39c276741ad35a3670d69ad1ce0d9b19b35a3981b36366c6cd863b358366c6cd86b35a369b41b4d8d9b1b3601b339c7384f48d69b466b6366c346cd8b69b18366c74d8e709d66b41acd6398d69b346cc35b19acd63900
  decide +kernel

theorem part_lllllrrrrlrrrrrlllrll : start.l.l.l.l.l.r.r.r.r.l.r.r.r.r.r.l.l.l.r.l.l.ok :=
  Work.join start.l.l.l.l.l.r.r.r.r.l.r.r.r.r.r.l.l.l.r.l.l (by decide +kernel) part_lllllrrrrlrrrrrlllrlll part_lllllrrrrlrrrrrlllrllr

theorem part_lllllrrrrlrrrrrlllrlrll : start.l.l.l.l.l.r.r.r.r.l.r.r.r.r.r.l.l.l.r.l.r.l.l.ok := by
  apply Work.checked _ 0x1b3366c6cd835ce0d99b3636c1b0db1b46b635b07386d8db0db1b60d8365ad36366c1b38db1b606cb59b1b360d9b1b4da06cd98d9b0d9b1b3660e71ce0d9b31b361b36366cc1b38d9b00dad361e46d9c31b38db1b60e63671b4da1c1d66c36d360ecd86b670371b1b366366cc1b8dc1b636366b1b35839c6ce00d9b1cd86c738c6ce3346d36c36358d9b19a1b3366368da6c6e0d9b1b1b3630d69b361b61b36361b366c3639c606d8db0dc358e54db1b47386c6ce330d66c6b361ad86cd8e707335a3639c61b36366b0d9b0d9c730d9b1b361b1ce300
  decide +kernel

theorem part_lllllrrrrlrrrrrlllrlrlr : start.l.l.l.l.l.r.r.r.r.l.r.r.r.r.r.l.l.l.r.l.r.l.r.ok := by
  apply Work.checked _ 0x6d9c6c6ccd98d9b1b3700db36363666b1b36367300eb4d6875a6b40e6ccd9b4738738e6073666b39c366c07b2d983d96cc03b4c791b59b346c36cd8c1e63c875ac70ecc35b3635a6b4366c1ada6d86c0eb64e1d6980
  decide +kernel

theorem part_lllllrrrrlrrrrrlllrlrl : start.l.l.l.l.l.r.r.r.r.l.r.r.r.r.r.l.l.l.r.l.r.l.ok :=
  Work.join start.l.l.l.l.l.r.r.r.r.l.r.r.r.r.r.l.l.l.r.l.r.l (by decide +kernel) part_lllllrrrrlrrrrrlllrlrll part_lllllrrrrlrrrrrlllrlrlr

theorem part_lllllrrrrlrrrrrlllrlrrl : start.l.l.l.l.l.r.r.r.r.l.r.r.r.r.r.l.l.l.r.l.r.r.l.ok := by
  apply Work.checked _ 0x1b66c6cd834e66cd98d9b06e360d5a9ab51b4d8d6c6b60c36cb61b31ad69b1b360e7473a06ad356a35a6b86cd8d9b07303b316d9b1b0e706b535a3666d8da11d634eccd8738d8357272d1b366c6cd8340d9b1b361b361b3639c1b36366c366c39c6c1ad35b0d9b0e668d69ad86cd873341b336635a35a6c6cd83666cc6b46d8db0d9b0366b1ad1b36361acd9b0d6c366c73806cd8d9b0d9a6c3668d9b1b361b361ce360d69b1b361b1ad8db0d9b0d60e666ce1ad86ccd86ccd8d69b0d6c366c6ce06b35a366c35a366c6cd86cd86ce3600
  decide +kernel

theorem part_lllllrrrrlrrrrrlllrlrrr : start.l.l.l.l.l.r.r.r.r.l.r.r.r.r.r.l.l.l.r.l.r.r.r.ok := by
  apply Work.checked _ 0x6db2d98d99b360373363666cc6cd8d9b00ed875a6d039b5a6e1b381cd99ad8e70e71b8076b43d96cc03b4c76986d66ce1b436ccd9b0da074f30765b8c6d0ecb9c636835ccd8d9c730d9b06b666c6cd8d9b06cd80ed31d72700
  decide +kernel

theorem part_lllllrrrrlrrrrrlllrlrr : start.l.l.l.l.l.r.r.r.r.l.r.r.r.r.r.l.l.l.r.l.r.r.ok :=
  Work.join start.l.l.l.l.l.r.r.r.r.l.r.r.r.r.r.l.l.l.r.l.r.r (by decide +kernel) part_lllllrrrrlrrrrrlllrlrrl part_lllllrrrrlrrrrrlllrlrrr

theorem part_lllllrrrrlrrrrrlllrlr : start.l.l.l.l.l.r.r.r.r.l.r.r.r.r.r.l.l.l.r.l.r.ok :=
  Work.join start.l.l.l.l.l.r.r.r.r.l.r.r.r.r.r.l.l.l.r.l.r (by decide +kernel) part_lllllrrrrlrrrrrlllrlrl part_lllllrrrrlrrrrrlllrlrr

theorem part_lllllrrrrlrrrrrlllrl : start.l.l.l.l.l.r.r.r.r.l.r.r.r.r.r.l.l.l.r.l.ok :=
  Work.join start.l.l.l.l.l.r.r.r.r.l.r.r.r.r.r.l.l.l.r.l (by decide +kernel) part_lllllrrrrlrrrrrlllrll part_lllllrrrrlrrrrrlllrlr

theorem part_lllllrrrrlrrrrrlllrrlll : start.l.l.l.l.l.r.r.r.r.l.r.r.r.r.r.l.l.l.r.r.l.l.l.ok := by
  apply Work.checked _ 0x1cb4e8dce16b989d2e435a746d2d93720d5a6ad1ce33354d666c86ab5a36666a6ccd40
  decide +kernel

theorem part_lllllrrrrlrrrrrlllrrllrl : start.l.l.l.l.l.r.r.r.r.l.r.r.r.r.r.l.l.l.r.r.l.l.r.l.ok := by
  apply Work.checked _ 0x1b39a38d9b18d9b19cc8d9ac71b38e1b36339c4366c71acd6c361ad8cd9b186cd8cd9b1b0d9b19b363039b1cd86c6cd8c738cd1b3635b0dc39c6c366c66cc1b36366c36c35b1b61b8366d871b3630d69b361b61b4d8e6c1b39b0d8d9b180
  decide +kernel

theorem part_lllllrrrrlrrrrrlllrrllrr : start.l.l.l.l.l.r.r.r.r.l.r.r.r.r.r.l.l.l.r.r.l.l.r.r.ok := by
  apply Work.checked _ 0x1b366366c366cc6cd983671b360d9b31b361b358d9b06ce367035b1ad86b635b072d9b06b635b0d6c6b60e67380d69ce1ce361ccd8d9c6cc1ad8db0d9b1b3606b4e70e71ce0d9b1ad8d9835b1b61ad8db01b36366c35a6cd8366c6d368366c6cd86cd366c1b4d8da6c0366c6c6cd698d9ad30738d9b06b63639b1b60e5c86d8da366c6b60dce0db1b46d8db06e606cd8e6366c6e361ad35a39c6b40da6d1ad8d6c0d9b1b1ad399b0d6a6cd681b6368db1b40d9b1b361b3636730738da6c1b398d9b30d9cc6cd983671b3600
  decide +kernel

theorem part_lllllrrrrlrrrrrlllrrllr : start.l.l.l.l.l.r.r.r.r.l.r.r.r.r.r.l.l.l.r.r.l.l.r.ok :=
  Work.join start.l.l.l.l.l.r.r.r.r.l.r.r.r.r.r.l.l.l.r.r.l.l.r (by decide +kernel) part_lllllrrrrlrrrrrlllrrllrl part_lllllrrrrlrrrrrlllrrllrr

theorem part_lllllrrrrlrrrrrlllrrll : start.l.l.l.l.l.r.r.r.r.l.r.r.r.r.r.l.l.l.r.r.l.l.ok :=
  Work.join start.l.l.l.l.l.r.r.r.r.l.r.r.r.r.r.l.l.l.r.r.l.l (by decide +kernel) part_lllllrrrrlrrrrrlllrrlll part_lllllrrrrlrrrrrlllrrllr

theorem part_lllllrrrrlrrrrrlllrrlrl : start.l.l.l.l.l.r.r.r.r.l.r.r.r.r.r.l.l.l.r.r.l.r.l.ok := by
  apply Work.checked _ 0x1b9c4cd9c5cc9ccb50e71b8dc271ad368cda6d18d9b16cd8c0e99ce2d935686b71b138da6c5b3631b38b9c40
  decide +kernel

theorem part_lllllrrrrlrrrrrlllrrlrrl : start.l.l.l.l.l.r.r.r.r.l.r.r.r.r.r.l.l.l.r.r.l.r.r.l.ok := by
  apply Work.checked _ 0x1ad366c36c369b46cd83669b361b46d368dc0d9b1b46cd8db06cd636366c6d80d9ad1b1b35a366c1b3668e359b346d81b3638d9b1b0d9b1c6cd8da03666c6d33661b3586d368d9b41acd63566cd8366c366c6cd81ad35b0d9b0d9b1b360d9a6cd86cd86cd8d9b01b36366730d9b0d9b1b361b358366c6ce3661b361b3635b0d9b0366cd1ad86cd8d9b06b366c36c366d1b3600
  decide +kernel

theorem part_lllllrrrrlrrrrrlllrrlrrr : start.l.l.l.l.l.r.r.r.r.l.r.r.r.r.r.l.l.l.r.r.l.r.r.r.ok := by
  apply Work.checked _ 0x6b4d70d9b1b360d69b4366c6cd86ce6366cc1b38da6c0e71ce16b4da35a6b60e71b80e71cc6cd8e66c1ad35b06cdc371b0d9b1b339835a6d1ad8d9b01ce39b0cd69ad1acd9b0738e700e71b1b398e66d306d361b3636366b4c6cd698399b36073a366d0cda6c6b635b06e381b34d99b31b3367035b1ad0d9c6c6ce366c35a6d1b8da06d36366c6b60369b1d36866b4d68d9b1b360e71ce00
  decide +kernel

theorem part_lllllrrrrlrrrrrlllrrlrr : start.l.l.l.l.l.r.r.r.r.l.r.r.r.r.r.l.l.l.r.r.l.r.r.ok :=
  Work.join start.l.l.l.l.l.r.r.r.r.l.r.r.r.r.r.l.l.l.r.r.l.r.r (by decide +kernel) part_lllllrrrrlrrrrrlllrrlrrl part_lllllrrrrlrrrrrlllrrlrrr

theorem part_lllllrrrrlrrrrrlllrrlr : start.l.l.l.l.l.r.r.r.r.l.r.r.r.r.r.l.l.l.r.r.l.r.ok :=
  Work.join start.l.l.l.l.l.r.r.r.r.l.r.r.r.r.r.l.l.l.r.r.l.r (by decide +kernel) part_lllllrrrrlrrrrrlllrrlrl part_lllllrrrrlrrrrrlllrrlrr

theorem part_lllllrrrrlrrrrrlllrrl : start.l.l.l.l.l.r.r.r.r.l.r.r.r.r.r.l.l.l.r.r.l.ok :=
  Work.join start.l.l.l.l.l.r.r.r.r.l.r.r.r.r.r.l.l.l.r.r.l (by decide +kernel) part_lllllrrrrlrrrrrlllrrll part_lllllrrrrlrrrrrlllrrlr

theorem part_lllllrrrrlrrrrrlllrrrl : start.l.l.l.l.l.r.r.r.r.l.r.r.r.r.r.l.l.l.r.r.r.l.ok := by
  apply Work.checked _ 0x74dcd8e0e6c3666b4d9b0da67381b63636c6d06cce6c6b439c7380eb66c6cd81d738c366c6c6cd8d9b01d6b4e0eb586b63635b1ad803e4799cc6b60e5b381cf49b0766c6cd83666cd8d8dad1b603ad361cce5b4e00e5ca69b370cd9b18d5a1b66d1c36a3699cd8e6c361cb67181ab4b6c6d869ce31a8d6d8e8c6d1ab663636c6d86e0d99ca03969b2d1ccda6c38dc939c6cd86738e70c1ab537319c9ae70b641ab54d9c665b38ccd50ea72ab9c66680
  decide +kernel

theorem part_lllllrrrrlrrrrrlllrrrrl : start.l.l.l.l.l.r.r.r.r.l.r.r.r.r.r.l.l.l.r.r.r.r.l.ok := by
  apply Work.checked _ 0x1b9c2dce135d236d8da19cb6c6d831ad35a399b3610e9726e47670b6d3618e9d1b9c20d9b1ce19ce331ce39c336661b636c366c358da6d1b86c366c6cd86c6cd8e70d81b38e70cd4e66c66b30db1b46cd86c6d368e70d86cd8d9b0cd9b1ce180
  decide +kernel

theorem part_lllllrrrrlrrrrrlllrrrrrl : start.l.l.l.l.l.r.r.r.r.l.r.r.r.r.r.l.l.l.r.r.r.r.r.l.ok := by
  apply Work.checked _ 0x6b9938d9ac6cd61b360d699b636c360d9b1b33586b61b36366c366c1b34d9b0db0d6c6d86e036ccd8d9b1ce0d6c1b669b4e706d06d3366c6cd86cd83699b36366c35b00e719cce61ad46cd6366b0d9b06b358d8db1e1c87336371b0d9a6b4738d6c0d9b360d6c6b61b360d69ad1ad366b06cd86d8db0e701b366b46cd86d368e706d8d9b0366cd98d9ce0d9b039c673398e1b51b366366d30d9b360738b99b18da366cc6cd661b3600
  decide +kernel

theorem part_lllllrrrrlrrrrrlllrrrrrr : start.l.l.l.l.l.r.r.r.r.l.r.r.r.r.r.l.l.l.r.r.r.r.r.r.ok := by
  apply Work.checked _ 0x7536cd8d9b03a9b66c6cd80d66cd8d68d9b1ce06cd8d9b1ad81b3366c6cd86d368e7036c6c6b635b00eda6c6cd81d6cc371b1b36366c075ad39c366c0eb9c61b3636366c6cd803d9b1b079c7386cd835b8d81eb4d83b3639c366c1ada6c07666cc36cd8d8d9ad1b603b38d9873366c6c6d68dac00
  decide +kernel

theorem part_lllllrrrrlrrrrrlllrrrrr : start.l.l.l.l.l.r.r.r.r.l.r.r.r.r.r.l.l.l.r.r.r.r.r.ok :=
  Work.join start.l.l.l.l.l.r.r.r.r.l.r.r.r.r.r.l.l.l.r.r.r.r.r (by decide +kernel) part_lllllrrrrlrrrrrlllrrrrrl part_lllllrrrrlrrrrrlllrrrrrr

theorem part_lllllrrrrlrrrrrlllrrrr : start.l.l.l.l.l.r.r.r.r.l.r.r.r.r.r.l.l.l.r.r.r.r.ok :=
  Work.join start.l.l.l.l.l.r.r.r.r.l.r.r.r.r.r.l.l.l.r.r.r.r (by decide +kernel) part_lllllrrrrlrrrrrlllrrrrl part_lllllrrrrlrrrrrlllrrrrr

theorem part_lllllrrrrlrrrrrlllrrr : start.l.l.l.l.l.r.r.r.r.l.r.r.r.r.r.l.l.l.r.r.r.ok :=
  Work.join start.l.l.l.l.l.r.r.r.r.l.r.r.r.r.r.l.l.l.r.r.r (by decide +kernel) part_lllllrrrrlrrrrrlllrrrl part_lllllrrrrlrrrrrlllrrrr

theorem part_lllllrrrrlrrrrrlllrr : start.l.l.l.l.l.r.r.r.r.l.r.r.r.r.r.l.l.l.r.r.ok :=
  Work.join start.l.l.l.l.l.r.r.r.r.l.r.r.r.r.r.l.l.l.r.r (by decide +kernel) part_lllllrrrrlrrrrrlllrrl part_lllllrrrrlrrrrrlllrrr

theorem part_lllllrrrrlrrrrrlllr : start.l.l.l.l.l.r.r.r.r.l.r.r.r.r.r.l.l.l.r.ok :=
  Work.join start.l.l.l.l.l.r.r.r.r.l.r.r.r.r.r.l.l.l.r (by decide +kernel) part_lllllrrrrlrrrrrlllrl part_lllllrrrrlrrrrrlllrr

theorem part_lllllrrrrlrrrrrlll : start.l.l.l.l.l.r.r.r.r.l.r.r.r.r.r.l.l.l.ok :=
  Work.join start.l.l.l.l.l.r.r.r.r.l.r.r.r.r.r.l.l.l (by decide +kernel) part_lllllrrrrlrrrrrllll part_lllllrrrrlrrrrrlllr

theorem part_lllllrrrrlrrrrrllr : start.l.l.l.l.l.r.r.r.r.l.r.r.r.r.r.l.l.r.ok := by
  apply Work.checked _ 0x1b3b29bc8c6ce336cd8d69d034d9b16e71b1ad35a07236675866b6b6360d0376e61d66c1ce0d99d69b86e360d9b11ceccd9c1ce39c306bb38d86cc8de66c3664036b6e318e1de4d1b87380
  decide +kernel

theorem part_lllllrrrrlrrrrrll : start.l.l.l.l.l.r.r.r.r.l.r.r.r.r.r.l.l.ok :=
  Work.join start.l.l.l.l.l.r.r.r.r.l.r.r.r.r.r.l.l (by decide +kernel) part_lllllrrrrlrrrrrlll part_lllllrrrrlrrrrrllr

theorem part_lllllrrrrlrrrrrlrlll : start.l.l.l.l.l.r.r.r.r.l.r.r.r.r.r.l.r.l.l.l.ok := by
  apply Work.checked _ 0x6db5b886d66cb9c6073876e33983e6e1b87370d80eb47b4074ee4c3a6d6e27039c3e4c7b89c1b699b8e361ad436ce6339c6d873835b301d3cc036d69b2e71836b4e719ce36039c3dc6e1ce1ba3760e701ee370e70dd86ec1b8dc01eb643d73880e9b5ce27074dae64e07387ce270f530dce39c363a746d368738365b306e66c69d38da6d0e706b6603d31da600
  decide +kernel

theorem part_lllllrrrrlrrrrrlrllrllll : start.l.l.l.l.l.r.r.r.r.l.r.r.r.r.r.l.r.l.l.r.l.l.l.l.ok := by
  apply Work.checked _ 0x1b53399b31ccda707383666cd39c1b46b3636673360d9b03974e89b2d730d8d6c6b61c0dccb9d1b1a36872d9b1b363586d81b56cc70e5b36366c3700e666ae61a72d6a70f588e91b4da368e7473a0d69b2d1d686e4db30e9b40d69ad835a66b353686b4b59a6ad06d3a06ab5b31da4674a1b39b46da1ce1b35a36d0db1d06b35b039c5d3a3986e646b36359b0e6c74e0d999ac6b3586d8d6369ac0d69b36035cb98f2346cba71a38d99b31ab53369ac6c1b3a00
  decide +kernel

theorem part_lllllrrrrlrrrrrlrllrlllr : start.l.l.l.l.l.r.r.r.r.l.r.r.r.r.r.l.r.l.l.r.l.l.l.r.ok := by
  apply Work.checked _ 0x7b1d87386e8dd839c0f34d8dc6e0dc6e1b8d81b3636359ac6b3661acd63999ccc03d8f0e70dc6e1ce0765b8e1ae60d9b1b61acd8d99b30d669b339803d91b33639c7386e370e706cda39c39b1cd86d8db007cc8d9c6cc738e70dc71ce0da6c74e8738d98db1b6003ce8e743786f039d873a1b8dc0733669b361ab987339399cc3969cce601dc66e3c1b2dc70366792e573398794079c6c78f0dc0d99b8dc3c6730dc6c6e360d9cc6ce61ce8e7403ce363c71ce06ccdc71cce61b8e6371cc1b3937239c73800
  decide +kernel

theorem part_lllllrrrrlrrrrrlrllrlll : start.l.l.l.l.l.r.r.r.r.l.r.r.r.r.r.l.r.l.l.r.l.l.l.ok :=
  Work.join start.l.l.l.l.l.r.r.r.r.l.r.r.r.r.r.l.r.l.l.r.l.l.l (by decide +kernel) part_lllllrrrrlrrrrrlrllrllll part_lllllrrrrlrrrrrlrllrlllr

theorem part_lllllrrrrlrrrrrlrllrllr : start.l.l.l.l.l.r.r.r.r.l.r.r.r.r.r.l.r.l.l.r.l.l.r.ok := by
  apply Work.checked _ 0x738ae7177389c3b5239c0
  decide +kernel

theorem part_lllllrrrrlrrrrrlrllrll : start.l.l.l.l.l.r.r.r.r.l.r.r.r.r.r.l.r.l.l.r.l.l.ok :=
  Work.join start.l.l.l.l.l.r.r.r.r.l.r.r.r.r.r.l.r.l.l.r.l.l (by decide +kernel) part_lllllrrrrlrrrrrlrllrlll part_lllllrrrrlrrrrrlrllrllr

theorem part_lllllrrrrlrrrrrlrllrlr : start.l.l.l.l.l.r.r.r.r.l.r.r.r.r.r.l.r.l.l.r.l.r.ok := by
  apply Work.checked _ 0x6f372cf30d0e63d31d0dd2c6e61b569b0da80
  decide +kernel

theorem part_lllllrrrrlrrrrrlrllrl : start.l.l.l.l.l.r.r.r.r.l.r.r.r.r.r.l.r.l.l.r.l.ok :=
  Work.join start.l.l.l.l.l.r.r.r.r.l.r.r.r.r.r.l.r.l.l.r.l (by decide +kernel) part_lllllrrrrlrrrrrlrllrll part_lllllrrrrlrrrrrlrllrlr

theorem part_lllllrrrrlrrrrrlrllrrllll : start.l.l.l.l.l.r.r.r.r.l.r.r.r.r.r.l.r.l.l.r.r.l.l.l.l.ok := by
  apply Work.checked _ 0x74e8dc36e86dc1ce0d97339d0c371c6cc6ce3661b8d636c6ce075a33693b1c6d8c39c6e31ce36c606ce363566c6cd80da6c6e63687339c1ad9c3998d6e3874cd8369b1b98da06cd8d69b06b3568d5acd0d672d1acd968366c6cd8d680e9d1b1b636c39c1ab6586ccd98d6a36c73386d3960e66cc751ce371c366cc0d9b1ad981b9368dc9b439c73a0d738e1b4cdc1ae718da66c1b98dcc374c6e60366c6b360d969ab46b34d6686cb4d5a366726ccd906cd8d9b300d9cd8e6c39c371b1b8d87383666b4d81b8b9c70db235b31ad1ab59a35b306ccd9b01b3a6d1d3687386e35b0dc6b60db1b606ccd99b039c5d3a3706d91b34d66c399cc3999a6cce3586cd369b03671b3600
  decide +kernel

theorem part_lllllrrrrlrrrrrlrllrrlllr : start.l.l.l.l.l.r.r.r.r.l.r.r.r.r.r.l.r.l.l.r.r.l.l.l.r.ok := by
  apply Work.checked _ 0x6e7138d99b34733986d358d71ac369b1d3606ccd9b035a673398e706b46b4da356b1ad60d9b360373271b38d8e66c359ac6b51d363a6c0d9b3606cce71cc738368d6c6b46b35a3666cc1b36680dce2e673870dc872d9b1ad361ad81b9c5ce39c361b643a5b36366c6b435b00
  decide +kernel

theorem part_lllllrrrrlrrrrrlrllrrlll : start.l.l.l.l.l.r.r.r.r.l.r.r.r.r.r.l.r.l.l.r.r.l.l.l.ok :=
  Work.join start.l.l.l.l.l.r.r.r.r.l.r.r.r.r.r.l.r.l.l.r.r.l.l.l (by decide +kernel) part_lllllrrrrlrrrrrlrllrrllll part_lllllrrrrlrrrrrlrllrrlllr

theorem part_lllllrrrrlrrrrrlrllrrllr : start.l.l.l.l.l.r.r.r.r.l.r.r.r.r.r.l.r.l.l.r.r.l.l.r.ok := by
  apply Work.checked _ 0x7a746c6e370e703b368f1b8371b873c0738d8d9b1b361b36366b00f63b0dc3746e87381da7346e3706e370f1b80d9b1b1b358d66b0d66b1acd600f46e71c6e386d8d8d6c6c07b2366c738d8f1b8738366c7386ce70d9b800ee370e78371bb06e06d9b86e1b4d86b939730e9ae4079d1ce86e3706ec39d8371b80e5b8dc371b0d69b0e5c9cce7072e4e5cc01d99cc36e3a35a35b1b80f38cdc706ccdc6e1cb98734f1b0734d9c8dc73800
  decide +kernel

theorem part_lllllrrrrlrrrrrlrllrrll : start.l.l.l.l.l.r.r.r.r.l.r.r.r.r.r.l.r.l.l.r.r.l.l.ok :=
  Work.join start.l.l.l.l.l.r.r.r.r.l.r.r.r.r.r.l.r.l.l.r.r.l.l (by decide +kernel) part_lllllrrrrlrrrrrlrllrrlll part_lllllrrrrlrrrrrlrllrrllr

theorem part_lllllrrrrlrrrrrlrllrrlr : start.l.l.l.l.l.r.r.r.r.l.r.r.r.r.r.l.r.l.l.r.r.l.r.ok := by
  apply Work.checked _ 0x738ae7175ce270eb9c4e839c0
  decide +kernel

theorem part_lllllrrrrlrrrrrlrllrrl : start.l.l.l.l.l.r.r.r.r.l.r.r.r.r.r.l.r.l.l.r.r.l.ok :=
  Work.join start.l.l.l.l.l.r.r.r.r.l.r.r.r.r.r.l.r.l.l.r.r.l (by decide +kernel) part_lllllrrrrlrrrrrlrllrrll part_lllllrrrrlrrrrrlrllrrlr
