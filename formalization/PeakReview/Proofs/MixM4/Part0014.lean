module

public import PeakReview.Proofs.MixM4.Part0013

/-! Mixed root 4, leaves 273816 through 293609 of the proposed subdivision.
The unsigned trace checks both children even if an earlier guard could have closed their parent. -/

@[expose] public section

namespace StatePeaks.Proof.Mesh.Fast.M4

set_option maxHeartbeats 40000000
set_option maxRecDepth 32768

theorem part_lllrlrrllrrllrrr : start.l.l.l.r.l.r.r.l.l.r.r.l.l.r.r.r.ok := by
  apply Work.checked _ 0x6cde43b0dd91c2e5a7b0b61d3726cc7381ad3636719cb1b0e6b4d81cf90e9d687a03c9cb93c4753b23b1d81d9b85b26cc365b26e38ce718e5c9d883b276606ce3670d9d4ec87607a3c3378636c9b31ce706e64ec0d69b1b31b3639874e686ad3598d69b61b6360da736701acd35a365a6b0367b1c3cb9176c3b8072e4b99b30d9cd86e361ad3c4768d9c36c6ce03ad1e2e4b999ccc00fa8bc49ab53acd1d617cb3582738bd440e6f2385d8d7383667386d8e3b870764d99b33603d1d3cc3d40733b4e1ad9a1d4ea0d9ba38367386b46d8f0dcd8760d69b6c1b4db603599a9ace3586b335a701e635b34397386dc336d8760759a35996b38d6007da45ea2c4d5aa75ac3b42fac13b34766169eb360b00
  decide +kernel

theorem part_lllrlrrllrrllrr : start.l.l.l.r.l.r.r.l.l.r.r.l.l.r.r.ok :=
  Work.join start.l.l.l.r.l.r.r.l.l.r.r.l.l.r.r (by decide +kernel) part_lllrlrrllrrllrrl part_lllrlrrllrrllrrr

theorem part_lllrlrrllrrllr : start.l.l.l.r.l.r.r.l.l.r.r.l.l.r.ok :=
  Work.join start.l.l.l.r.l.r.r.l.l.r.r.l.l.r (by decide +kernel) part_lllrlrrllrrllrl part_lllrlrrllrrllrr

theorem part_lllrlrrllrrll : start.l.l.l.r.l.r.r.l.l.r.r.l.l.ok :=
  Work.join start.l.l.l.r.l.r.r.l.l.r.r.l.l (by decide +kernel) part_lllrlrrllrrlll part_lllrlrrllrrllr

theorem part_lllrlrrllrrlr : start.l.l.l.r.l.r.r.l.l.r.r.l.r.ok := by
  apply Work.checked _ 0x1fd122ff2244fc54ea84be25f09d6c73361e5b03d6c23d6a1f407dad13c81cab69c6728d6b361d1ca74ad1b34d9b0d9b360da70d6b1b61c83d95ca06bda5910
  decide +kernel

theorem part_lllrlrrllrrl : start.l.l.l.r.l.r.r.l.l.r.r.l.ok :=
  Work.join start.l.l.l.r.l.r.r.l.l.r.r.l (by decide +kernel) part_lllrlrrllrrll part_lllrlrrllrrlr

theorem part_lllrlrrllrrrlllll : start.l.l.l.r.l.r.r.l.l.r.r.r.l.l.l.l.l.ok := by
  apply Work.checked _ 0x6cd8e71cc366c6cd398366cd86d8788e9ad86e86d3868d66ccd986cd8d69b0d6ce81ad35b30d66cd1b40f3871e38766b1b583b6360eb47681cacd63670da71c9d8738ce1cdb1b0e6c072b4e568db1b1c9b31ad68db0e4d9c60d9b1cad395a0e9adb1874d6b01cd398e6b1cc78e0d5b1acd8e66835a6acd61ad683a6b61ae41b9c69dc3c30e719a9cc6cda358e7198e61b3635b0da7199ab1ab340d66cd39c61acd8d669b0d71b335a00
  decide +kernel

theorem part_lllrlrrllrrrllllr : start.l.l.l.r.l.r.r.l.l.r.r.r.l.l.l.l.r.ok := by
  apply Work.checked _ 0x6d99b30d69b1b8cd53cc706b4e8d669b340d69acd986cd8d69b0d6ce80db336c7618d9a6d3607356c9ad603d3b0ce5d21b6c3998d6c68ecda1dc0eb351ab66c35ac1d9a8d9c61d9b43b80db1c59cac6cd8d39586b4d9b0d6b4369c36e0d6b46d869e0d6cd986ce386b68d601b9c6768db0c3956a7386da3337163c706cd8d68d9c5ca6ad1b3601d8e8ce64ece1c6c766c38d0d99b2738d39c680
  decide +kernel

theorem part_lllrlrrllrrrllll : start.l.l.l.r.l.r.r.l.l.r.r.r.l.l.l.l.ok :=
  Work.join start.l.l.l.r.l.r.r.l.l.r.r.r.l.l.l.l (by decide +kernel) part_lllrlrrllrrrlllll part_lllrlrrllrrrllllr

theorem part_lllrlrrllrrrlllr : start.l.l.l.r.l.r.r.l.l.r.r.r.l.l.l.r.ok := by
  apply Work.checked _ 0x7d63ad067d0c3ce335c87c9e260
  decide +kernel

theorem part_lllrlrrllrrrlll : start.l.l.l.r.l.r.r.l.l.r.r.r.l.l.l.ok :=
  Work.join start.l.l.l.r.l.r.r.l.l.r.r.r.l.l.l (by decide +kernel) part_lllrlrrllrrrllll part_lllrlrrllrrrlllr

theorem part_lllrlrrllrrrllrllll : start.l.l.l.r.l.r.r.l.l.r.r.r.l.l.r.l.l.l.l.ok := by
  apply Work.checked _ 0x79d9873618f38ce7187671ce30635a6b366c1b66c36c1ad35b343961cd6a6b6439b3681b66c738c366c6cd86b5a365b360356cd8d9a1acd9b0dc6ad980eb4d5b21ce6b406b668da34e6c36c71636a6d61ac6d368c366c733986cd3986d9a386b4d9b0d86cd8d9b0d9b360db1c36b46c1b2d936668d699da0d96c9b2d91b3c00de70ec370dcd9b06b4e70706d36c358d9c639b86e0d969b34d9b06b4e8f06b5366cc3671c1db43c0e566ac72b3586b366c36b0e4f1b0dac71a68d69ad919b38bc00
  decide +kernel

theorem part_lllrlrrllrrrllrlllrl : start.l.l.l.r.l.r.r.l.l.r.r.r.l.l.r.l.l.l.r.l.ok := by
  apply Work.checked _ 0x75a9b60ed360ed1da0eb4d9b36075a6b581ceb40d9b1cb1ccce1cdb1b0e7381ab66cd836b46c6dc0d69ad61b4e37036b4d9b0d69b3607366cd1b600db1c67326d8e33991acda6c1b36359b0d9b360db1c39c8d9b361b61c9b0d9b1ccd86b4d9b06cd9a36c1b68db3606b4d9b0d6b436c70e6c072b4e568d6b0db1b1a6ce31b5a363936c7186b4dc7a31b00
  decide +kernel

theorem part_lllrlrrllrrrllrlllrrl : start.l.l.l.r.l.r.r.l.l.r.r.r.l.l.r.l.l.l.r.r.l.ok := by
  apply Work.checked _ 0x1b36366c366cd836c70e9ad86c366cd86d8726c366c6cd86cd8d9b06d638e7606b4d9b0dad0e98e6c0d9b1ce1ae358f1e0738d68da6c6e33606cd8d69ab4366cd81b36366c39c6b4d681acd8d9b1cd8366c6ce35a0d9b361b60d6c6cd86e701ce363c71b0d6731b363c70366c6b4d5a1acd9b06d366c366c6cd80d9b1e38d86cd8d9a7381b34d66c35b3439ad1b4d9b0036c71a6ce26d638cdb1c472d3c789b06da356cd60e6e0db46366b686d8730d9b1ad35a1acd61b631b36359ac366cd83a60dce1cdb0c78e4735a6c35b1b361b0db68735b0e00
  decide +kernel

theorem part_lllrlrrllrrrllrlllrrr : start.l.l.l.r.l.r.r.l.l.r.r.r.l.l.r.l.l.l.r.r.r.ok := by
  apply Work.checked _ 0x6ae6cd83569cec0e7437338e7186ad9b1ccd81c36cd986cd366c39b81b6c366781d66cc6b4d9b039b35a35ad01d99b0d66c73639c1ad6c35b036ccd986cd8d69cc371b35b00eccd9366c73606d99b31b36366c00
  decide +kernel

theorem part_lllrlrrllrrrllrlllrr : start.l.l.l.r.l.r.r.l.l.r.r.r.l.l.r.l.l.l.r.r.ok :=
  Work.join start.l.l.l.r.l.r.r.l.l.r.r.r.l.l.r.l.l.l.r.r (by decide +kernel) part_lllrlrrllrrrllrlllrrl part_lllrlrrllrrrllrlllrrr

theorem part_lllrlrrllrrrllrlllr : start.l.l.l.r.l.r.r.l.l.r.r.r.l.l.r.l.l.l.r.ok :=
  Work.join start.l.l.l.r.l.r.r.l.l.r.r.r.l.l.r.l.l.l.r (by decide +kernel) part_lllrlrrllrrrllrlllrl part_lllrlrrllrrrllrlllrr

theorem part_lllrlrrllrrrllrlll : start.l.l.l.r.l.r.r.l.l.r.r.r.l.l.r.l.l.l.ok :=
  Work.join start.l.l.l.r.l.r.r.l.l.r.r.r.l.l.r.l.l.l (by decide +kernel) part_lllrlrrllrrrllrllll part_lllrlrrllrrrllrlllr

theorem part_lllrlrrllrrrllrllr : start.l.l.l.r.l.r.r.l.l.r.r.r.l.l.r.l.l.r.ok := by
  apply Work.checked _ 0x79c3b0ec760ed36c1d9b074ec0d99b1d8e1b6396371b0ed36879c03566b1cae3586d8e334e658d9b346d686b1b638bc06cd8e8e569cad1b3580e71cc79c3b0e61b36398d99ac76381b34db0d59ac6cd8365b363a03738cf1c61b336398d9b46b1ce31da70e7303669b31cace5639c66b01b66738c3666c738cd8d9c1b36359a6cd00
  decide +kernel

theorem part_lllrlrrllrrrllrll : start.l.l.l.r.l.r.r.l.l.r.r.r.l.l.r.l.l.ok :=
  Work.join start.l.l.l.r.l.r.r.l.l.r.r.r.l.l.r.l.l (by decide +kernel) part_lllrlrrllrrrllrlll part_lllrlrrllrrrllrllr

theorem part_lllrlrrllrrrllrlrll : start.l.l.l.r.l.r.r.l.l.r.r.r.l.l.r.l.r.l.l.ok := by
  apply Work.checked _ 0x73a2cd99b31d3a86ccd98e741d63ac1b2d399b1b360d96c9d366c0e703ac7616e89d69ad439b3683b1d83666c9d3a1acd4e707380
  decide +kernel

theorem part_lllrlrrllrrrllrlrlrl : start.l.l.l.r.l.r.r.l.l.r.r.r.l.l.r.l.r.l.r.l.ok := by
  apply Work.checked _ 0x75a366c6b4d86b5c0ecd46b66c3683666cc74d9b06ccd98e703b2d1acd8d69b0d66c6cd3607666c8d9b1acd86b35681ab4d9b1b343569b34d9a036ccd986b3706e1ad98da36e0da6c70d6b1ad1e1ad368e06ad9b1cce0d5a6cd8d9b0370d699b371b0d61b2d9ac61cda35a6cd81b2d9a635b239cda06cb66396cd0d5b46b2cd68356b1ad47600
  decide +kernel

theorem part_lllrlrrllrrrllrlrlrr : start.l.l.l.r.l.r.r.l.l.r.r.r.l.l.r.l.r.l.r.r.ok := by
  apply Work.checked _ 0x75366c74ce706cd8d99b03b2d91b36366c366c6cd80d969b3639c6c1b3364d9b1ccd80ed876c1d3b06b98d6738370738e70f1c39bc1d3c1d6c3c078e39c3b61d874ec0e719ccd873a2dc6c6c06e719d3b0c357336366036cd8d986b3635a72d0d6c6cd8371b4d9b01ab4d9b1b360d9b1acd61b366c1ce6d01d68d9b1cd361acd96d03b33646cd8d9b0d6b806f1c6e1e3c360da6c67272e46b9363670db26c730ec5da306ad36371c672732e9906b6399cc366c6cd980dc5a738d8f1d1ce81ad3568e69cc6e2dc4366c6b4d5a0da6b61b36366c03b2e46cd36366c6c366c6b1ae370d981d99ce2366c6b361ad68d9733400
  decide +kernel

theorem part_lllrlrrllrrrllrlrlr : start.l.l.l.r.l.r.r.l.l.r.r.r.l.l.r.l.r.l.r.ok :=
  Work.join start.l.l.l.r.l.r.r.l.l.r.r.r.l.l.r.l.r.l.r (by decide +kernel) part_lllrlrrllrrrllrlrlrl part_lllrlrrllrrrllrlrlrr

theorem part_lllrlrrllrrrllrlrl : start.l.l.l.r.l.r.r.l.l.r.r.r.l.l.r.l.r.l.ok :=
  Work.join start.l.l.l.r.l.r.r.l.l.r.r.r.l.l.r.l.r.l (by decide +kernel) part_lllrlrrllrrrllrlrll part_lllrlrrllrrrllrlrlr

theorem part_lllrlrrllrrrllrlrr : start.l.l.l.r.l.r.r.l.l.r.r.r.l.l.r.l.r.r.ok := by
  apply Work.checked _ 0x799ce18e744ed1b6361b8d9c1da70f381d68d9b1b361ad9b03ad46cd9b0da0d99b31cd9b06ccd98e701ccb8d58e71ce1ccc366cd86d8726dc1b638cf06d6b0d9b361b0d6d86d8d803738cec76186ccd4e9c36d86d8d86e3476c6d83ce03669b34732e3563671a72b00ec7619d8ed09e63a3b1d83b636879c1d68ed01b636c33ad1b6863a71b1da70e7383b47600
  decide +kernel

theorem part_lllrlrrllrrrllrlr : start.l.l.l.r.l.r.r.l.l.r.r.r.l.l.r.l.r.ok :=
  Work.join start.l.l.l.r.l.r.r.l.l.r.r.r.l.l.r.l.r (by decide +kernel) part_lllrlrrllrrrllrlrl part_lllrlrrllrrrllrlrr

theorem part_lllrlrrllrrrllrl : start.l.l.l.r.l.r.r.l.l.r.r.r.l.l.r.l.ok :=
  Work.join start.l.l.l.r.l.r.r.l.l.r.r.r.l.l.r.l (by decide +kernel) part_lllrlrrllrrrllrll part_lllrlrrllrrrllrlr

theorem part_lllrlrrllrrrllrr : start.l.l.l.r.l.r.r.l.l.r.r.r.l.l.r.r.ok := by
  apply Work.checked _ 0x77163b3630db930
  decide +kernel

theorem part_lllrlrrllrrrllr : start.l.l.l.r.l.r.r.l.l.r.r.r.l.l.r.ok :=
  Work.join start.l.l.l.r.l.r.r.l.l.r.r.r.l.l.r (by decide +kernel) part_lllrlrrllrrrllrl part_lllrlrrllrrrllrr

theorem part_lllrlrrllrrrll : start.l.l.l.r.l.r.r.l.l.r.r.r.l.l.ok :=
  Work.join start.l.l.l.r.l.r.r.l.l.r.r.r.l.l (by decide +kernel) part_lllrlrrllrrrlll part_lllrlrrllrrrllr

theorem part_lllrlrrllrrrlrlll : start.l.l.l.r.l.r.r.l.l.r.r.r.l.r.l.l.l.ok := by
  apply Work.checked _ 0x6cba7586e86ce1b0d974ec37435c9d0d83766c471ba386c6cb719b239c6d86e386cc768da70db1cc0eb1cb4b6719cc8369acd61b68377247a86e8f01ba38d751d0d8d78c7336c70766365ce70d81ad8b9569e32cd50e96b5886e8f435d47900
  decide +kernel

theorem part_lllrlrrllrrrlrllr : start.l.l.l.r.l.r.r.l.l.r.r.r.l.r.l.l.r.ok := by
  apply Work.checked _ 0x72e4b5b1d8e3707635b06cd636c1b38dc7039725b34ec6b9835ac6ad3959a1cb5b183671ba8e80f927b12ece9d81d0793f4708753956ce2e50e750762e4770ee0ceb46e6b063c9c6c7366cc6d83b8e0dc0e65a6d362e591b4e5720e9e2d1d3979c3c81ad8e55cb439b4074da8f279c43aa6ab67166a874bcaa0e5c8e67386b346d38f3870e6c6d6c1cf06cd639b360dc6d68072b3536c719c72b0da6b61b68726e1b8e2c6cd8d9b0d9b360d9c39ba0d9ad1b61a70359cac746e38b354dad1c7273878ccc06cd8e9adb18356b1aab9999a872d5ab400
  decide +kernel

theorem part_lllrlrrllrrrlrll : start.l.l.l.r.l.r.r.l.l.r.r.r.l.r.l.l.ok :=
  Work.join start.l.l.l.r.l.r.r.l.l.r.r.r.l.r.l.l (by decide +kernel) part_lllrlrrllrrrlrlll part_lllrlrrllrrrlrllr

theorem part_lllrlrrllrrrlrlr : start.l.l.l.r.l.r.r.l.l.r.r.r.l.r.l.r.ok := by
  apply Work.checked _ 0x6ce7176cf20ec1e71ce0e70ecfc38762ed87c01f600
  decide +kernel

theorem part_lllrlrrllrrrlrl : start.l.l.l.r.l.r.r.l.l.r.r.r.l.r.l.ok :=
  Work.join start.l.l.l.r.l.r.r.l.l.r.r.r.l.r.l (by decide +kernel) part_lllrlrrllrrrlrll part_lllrlrrllrrrlrlr

theorem part_lllrlrrllrrrlrrllll : start.l.l.l.r.l.r.r.l.l.r.r.r.l.r.r.l.l.l.l.ok := by
  apply Work.checked _ 0x1ae6365cd8d835b31ccd9e31b03572ad1e2ad4e9ad86e87267a3321d2d72b1c0e7474ec1d4d5ab43d20db1c6e6d0ec1e35b0dc36d1b398735b01cd9c368ec6da36d0739c0e6c735b0e706cdc7078d8d6c6cd86b4d839b1cd68db401b68e33395369b361b68726e1b68e330d9b1acd686d367306da386e1b4d9b0db43931acd68d669ab350d9b1b3366c0da6ce61b683a6b61b5b0366c6b35a1b4d9b06da3878f40356732d4746d8e34e53673686c731b638d0d6b406ce63666e30d66d386d3367386d03569cab46d8e32e54d9ad86da1c99b8e321b62d6732d1d00
  decide +kernel

theorem part_lllrlrrllrrrlrrlllrll : start.l.l.l.r.l.r.r.l.l.r.r.r.l.r.r.l.l.l.r.l.l.ok := by
  apply Work.checked _ 0x6b536c36c6c371b1b383b46d8e1b68d9c0d969b36366c1ad8d69b4366b606b366366b60d9b361b6075366c6cd86cd9b03ad1acd9b0dad00dc6c726cc6d8e34d9c61b8d9b0e6e0db1c3671b386ce0d9a6cd86b6686d8e1b366c36c36700d5a6ad1b638b71c4db1c66d8e21ad3569ab40
  decide +kernel

theorem part_lllrlrrllrrrlrrlllrlr : start.l.l.l.r.l.r.r.l.l.r.r.r.l.r.r.l.l.l.r.l.r.ok := by
  apply Work.checked _ 0x6ad9b1b360d69b361b5835c9acd9b06cd9b0db039b36636c1d6366cd1b40db33661b363c6c763a0d9b1ad35a06b66c6cd8366c6cd39c1b36399ac06d99b31b3366c0e96cd8e66c366cd80366cd86d86cc6d8d8e46b6636c398db1b1c86cd8e69ce0d9b1cd0d9b361b0d6c6b361b35b41b366c36c0d99b31b34d86cd9b0d86ccd98d9b360d6b46c03665ca732e51ad366c36d0d366cd86d8635b31b45ad98da306cd8e65ca72b940
  decide +kernel

theorem part_lllrlrrllrrrlrrlllrl : start.l.l.l.r.l.r.r.l.l.r.r.r.l.r.r.l.l.l.r.l.ok :=
  Work.join start.l.l.l.r.l.r.r.l.l.r.r.r.l.r.r.l.l.l.r.l (by decide +kernel) part_lllrlrrllrrrlrrlllrll part_lllrlrrllrrrlrrlllrlr

theorem part_lllrlrrllrrrlrrlllrr : start.l.l.l.r.l.r.r.l.l.r.r.r.l.r.r.l.l.l.r.r.ok := by
  apply Work.checked _ 0x1ce8dc366e8365b8e0e59ae4366c6cd86e366c1b366d0db06d8d8db0db86c0d6c6d361cdb0738ec6b606e3635b1b361cdb01d3b0dd0d936e1d3b0dd01b36366359ad1b3639c0d69b361acd8d9cc1b68da6cd80d9b1ce361b368d9a6b606cd68db1b360d9cda00e5c9b16ccdb1c3670e5cc730738d8e9d86c35b8c39672e4366cd86c6b6366c366c1b36c361b6363a6b61b836c6c0395a6ccb946e38b939b61b85b8d886d8d69cad40ecccd1d9c6ce1b072cb9ae1b8726e38e4397625b3a760d9b4e1b60d9c6d380753b23ccb4774786ce1b01d5a395b8e2e439d680
  decide +kernel

theorem part_lllrlrrllrrrlrrlllr : start.l.l.l.r.l.r.r.l.l.r.r.r.l.r.r.l.l.l.r.ok :=
  Work.join start.l.l.l.r.l.r.r.l.l.r.r.r.l.r.r.l.l.l.r (by decide +kernel) part_lllrlrrllrrrlrrlllrl part_lllrlrrllrrrlrrlllrr

theorem part_lllrlrrllrrrlrrlll : start.l.l.l.r.l.r.r.l.l.r.r.r.l.r.r.l.l.l.ok :=
  Work.join start.l.l.l.r.l.r.r.l.l.r.r.r.l.r.r.l.l.l (by decide +kernel) part_lllrlrrllrrrlrrllll part_lllrlrrllrrrlrrlllr

theorem part_lllrlrrllrrrlrrllr : start.l.l.l.r.l.r.r.l.l.r.r.r.l.r.r.l.l.r.ok := by
  apply Work.checked _ 0x759a6cc3969b16ce3c3670e671b03a9da66cc0e9ab586e0d9d4ec8761ba383671a6ce31cce46b4d6c36c70da6c6cc3b1b38763906ad358da719b331ccce506b4d66c36b41cab5a366c726cd1d8e4f183b1cab568366cd86d80e7473b06da8e86e346ce6399cc366cc6ccdcc6c0d5ab46ab4f1966a874b5ac60e6d1d35b074d5ad0f480
  decide +kernel

theorem part_lllrlrrllrrrlrrll : start.l.l.l.r.l.r.r.l.l.r.r.r.l.r.r.l.l.ok :=
  Work.join start.l.l.l.r.l.r.r.l.l.r.r.r.l.r.r.l.l (by decide +kernel) part_lllrlrrllrrrlrrlll part_lllrlrrllrrrlrrllr

theorem part_lllrlrrllrrrlrrlrlll : start.l.l.l.r.l.r.r.l.l.r.r.r.l.r.r.l.r.l.l.l.ok := by
  apply Work.checked _ 0x1d4eb34339c8e6cd36635b36074d9b361b41db43b606d99ce31b3635a6c0e9b38d98d9b3603b2d1b666cc0366c6d361ad366c1b8e1b8db41ad366c366b43939b06ccd9366c6cd8366cd86d86dc0d99b31ad366c1b638e0738e63a71d3b0359b1ccd63cc70369ae5686e0d6c6b61b36366c0d9b1ce39c1b36359cc1b8e1d368db3603573398e71b81ab4d68da6c669d8b64366c72b4e56839b46b4d9b01b3364d9b1ccd8366c6b4d686cd6c1b39b401b70d8d369c6366cd86d8726d8e30d99ce6360d9b1b38d9a1ad8d9ac1b386e366b435b8391b363a6730d9a6b35839ae1b8366c6cd86cd9b06e381b8db470da39cda1b4d6c36878f1c00
  decide +kernel

theorem part_lllrlrrllrrrlrrlrllrll : start.l.l.l.r.l.r.r.l.l.r.r.r.l.r.r.l.r.l.l.r.l.l.ok := by
  apply Work.checked _ 0x6cd8d9a6cc35a6cd60db1c371b3686dc1b30d9b1ccd86b4d66b06d6386cd8d9b0d9b360db1c0f1b8e1b46dc39ad86da0e78e03566b1ce361ae33636719c39b878d81b363668d5a6b1b4e38e606b635a732d0e6d81b36366cc39c6b635b01b34d9a395c6ac78e3560d9ac6cd8d9b039b586e0d9b1b361ae701e70e39c3b3687670763b40d59ac78d86e38d970f1e035a72b947933a6371b8726ce341b3635a72b506cd8f19cd8e0d9b1b366039c73878e3c706b4d63666b1ce4d81b3635a72b50d9b3606b6366c366ce600
  decide +kernel

theorem part_lllrlrrllrrrlrrlrllrlrl : start.l.l.l.r.l.r.r.l.l.r.r.r.l.r.r.l.r.l.l.r.l.r.l.ok := by
  apply Work.checked _ 0x1da36d8339d18f1ce1dc3b079b1b0e6e360dad3686b60366c5c9b35a36c2db1c46db0dc33c4d69b1b36366c1a6b366363906ad395a8dc71726cd9b0db0b71c41b3718e6735cc37036731b336c6c03a71ce1e636e0f06cd3b1c39b1ce1d9c3cc06b4e65ca39726e70d8b66c436c6b39972835b1b3661b36367300f68db0ce9d6186e2dc367170e786b836d16e369ad81ada2e6d81dad1ce839f00e65ca6c6e38da6c6e06b66368b6718e5728e6d1b1cd86ccd9b0d8db1b006ae71ce1b6a35b0f039966ac6b3586d368b70da7170e5c72e06b36366c3671729ad46d8e369b1b800
  decide +kernel

theorem part_lllrlrrllrrrlrrlrllrlrr : start.l.l.l.r.l.r.r.l.l.r.r.r.l.r.r.l.r.l.l.r.l.r.r.ok := by
  apply Work.checked _ 0x1ccd8e71b835a6c734e9c0d9b1ad3996a1b35b07368da6cd80d9b1ce361b36369b0736c3707368db36036cd8ec6d861ab4d68d9672b1b8d60d6c6d1acd8d9b01ad366c6cd8366c6b4d686cd9b06ce6d00
  decide +kernel

theorem part_lllrlrrllrrrlrrlrllrlr : start.l.l.l.r.l.r.r.l.l.r.r.r.l.r.r.l.r.l.l.r.l.r.ok :=
  Work.join start.l.l.l.r.l.r.r.l.l.r.r.r.l.r.r.l.r.l.l.r.l.r (by decide +kernel) part_lllrlrrllrrrlrrlrllrlrl part_lllrlrrllrrrlrrlrllrlrr

theorem part_lllrlrrllrrrlrrlrllrl : start.l.l.l.r.l.r.r.l.l.r.r.r.l.r.r.l.r.l.l.r.l.ok :=
  Work.join start.l.l.l.r.l.r.r.l.l.r.r.r.l.r.r.l.r.l.l.r.l (by decide +kernel) part_lllrlrrllrrrlrrlrllrll part_lllrlrrllrrrlrrlrllrlr

theorem part_lllrlrrllrrrlrrlrllrr : start.l.l.l.r.l.r.r.l.l.r.r.r.l.r.r.l.r.l.l.r.r.ok := by
  apply Work.checked _ 0x1ccecb4d9b1b3607359b31b366c0758eccd06b9c6c738dc0d969ce363a71b039d40
  decide +kernel

theorem part_lllrlrrllrrrlrrlrllr : start.l.l.l.r.l.r.r.l.l.r.r.r.l.r.r.l.r.l.l.r.ok :=
  Work.join start.l.l.l.r.l.r.r.l.l.r.r.r.l.r.r.l.r.l.l.r (by decide +kernel) part_lllrlrrllrrrlrrlrllrl part_lllrlrrllrrrlrrlrllrr

theorem part_lllrlrrllrrrlrrlrll : start.l.l.l.r.l.r.r.l.l.r.r.r.l.r.r.l.r.l.l.ok :=
  Work.join start.l.l.l.r.l.r.r.l.l.r.r.r.l.r.r.l.r.l.l (by decide +kernel) part_lllrlrrllrrrlrrlrlll part_lllrlrrllrrrlrrlrllr

theorem part_lllrlrrllrrrlrrlrlrl : start.l.l.l.r.l.r.r.l.l.r.r.r.l.r.r.l.r.l.r.l.ok := by
  apply Work.checked _ 0x7a761b3703cb43b334d6c6cd81e6b1aec03ace6371b3607a6c6cdc06b66c6cc359d8d9b00d69cb916e70e6b61b83c6d8e06d9d0dc6c74da3740dc9b90dacd61b36399ce0d6c733607639c6cda1b37400dc71729cda370b71b11b370e70ce6c6e1366c6cd86cd6b41c9b4d9b0e6d0c1ab95a8d99729b8d8b6710399a6d8d8e61b639398d9d3686da3706d8d9c06b6e1c36ac39b869a9ce35a6b60d9639b8680
  decide +kernel

theorem part_lllrlrrllrrrlrrlrlrrl : start.l.l.l.r.l.r.r.l.l.r.r.r.l.r.r.l.r.l.r.r.l.ok := by
  apply Work.checked _ 0x6da39b60dc6da0e4d99ce3706359cc6cd3cc706cd8e71b341b8e1ce36734371cd6c0d98366d86ce686d6c39ad81b8e1cd8d8e71b4db03661e38f38760ec71b6c35b0359c6e38d986acd58ec7876380da9ab95a86e0d6738734ec706d35b0d6b46cdb1c0736a36039c6e16e49b4d9ac36d0cdb86c46e36d60e783396e38639c6b474e8d9c6cc1ad6399cb41b26db0e6cd60dc6da0e40dc6c6c6b635b0db0e746c1ce3a760e6c366c6cd61b366366cd06d36c35b1b3601cd34db8729cd0e6e8726cc73635b1b360d6b61b439b61bb0e00
  decide +kernel

theorem part_lllrlrrllrrrlrrlrlrrr : start.l.l.l.r.l.r.r.l.l.r.r.r.l.r.r.l.r.l.r.r.r.ok := by
  apply Work.checked _ 0x1b671cc6cd8d9cc0e6b6366371ad80db339c61ad9b1b3035ccd8d9873336b61b360758eccd0359ac7635b06cdb0dc36735b01b3743670e71b81d99a359b1ccd86ce35a6d036b3661b3359b0d9b3601ae71b1b3835b1b361cda86d38d9b1b360367635b06cdb0dc39c7635b00e5ce363c71ce0d9a7346cd63b1c076668e69cc738d86d35a359b1b3400
  decide +kernel

theorem part_lllrlrrllrrrlrrlrlrr : start.l.l.l.r.l.r.r.l.l.r.r.r.l.r.r.l.r.l.r.r.ok :=
  Work.join start.l.l.l.r.l.r.r.l.l.r.r.r.l.r.r.l.r.l.r.r (by decide +kernel) part_lllrlrrllrrrlrrlrlrrl part_lllrlrrllrrrlrrlrlrrr

theorem part_lllrlrrllrrrlrrlrlr : start.l.l.l.r.l.r.r.l.l.r.r.r.l.r.r.l.r.l.r.ok :=
  Work.join start.l.l.l.r.l.r.r.l.l.r.r.r.l.r.r.l.r.l.r (by decide +kernel) part_lllrlrrllrrrlrrlrlrl part_lllrlrrllrrrlrrlrlrr

theorem part_lllrlrrllrrrlrrlrl : start.l.l.l.r.l.r.r.l.l.r.r.r.l.r.r.l.r.l.ok :=
  Work.join start.l.l.l.r.l.r.r.l.l.r.r.r.l.r.r.l.r.l (by decide +kernel) part_lllrlrrllrrrlrrlrll part_lllrlrrllrrrlrrlrlr

theorem part_lllrlrrllrrrlrrlrrl : start.l.l.l.r.l.r.r.l.l.r.r.r.l.r.r.l.r.r.l.ok := by
  apply Work.checked _ 0x758db4339d4639b6361cd9b07c3b81d66cc6cd9b039b358dac0eb351b6cc0366b46d869b86d8e2c6cd8db0e58db1b1b06cd8d9b0d69b360db1c371b6835a6cd86b5a1cc7360d69b36366c1b366c36c36c1acd6366cd836c71c072b94e56a366cc366cd86d869b38c6cd9b0db0d36c7186cce731b00ee1d86e1b68db0c734d8ec7439b6361d8e5876c3b8072b5395a35b0d9ad1b61a6e1b638b1b358d6b0e58db1c660d9b1b61ccb94e56a366b00
  decide +kernel

theorem part_lllrlrrllrrrlrrlrrr : start.l.l.l.r.l.r.r.l.l.r.r.r.l.r.r.l.r.r.r.ok := by
  apply Work.checked _ 0x1cda71c3cb0eb5366c1db1b03b1ad8d9b0d9ce076761b360756cd983ad366b403969c5b3639636719c1ce370d9c366c39726d0db3661b638db06ce70d9c780365a6d8e336711cb7470cd724d9b1b361b366c1c9b3636c306ad5a3969b638b6641ad8d9b8d8d8369ad603d9c387968bcd63741f1d01d93ba3670d81d63956ce2e50e7581b3a743a6ad61e80
  decide +kernel

theorem part_lllrlrrllrrrlrrlrr : start.l.l.l.r.l.r.r.l.l.r.r.r.l.r.r.l.r.r.ok :=
  Work.join start.l.l.l.r.l.r.r.l.l.r.r.r.l.r.r.l.r.r (by decide +kernel) part_lllrlrrllrrrlrrlrrl part_lllrlrrllrrrlrrlrrr

theorem part_lllrlrrllrrrlrrlr : start.l.l.l.r.l.r.r.l.l.r.r.r.l.r.r.l.r.ok :=
  Work.join start.l.l.l.r.l.r.r.l.l.r.r.r.l.r.r.l.r (by decide +kernel) part_lllrlrrllrrrlrrlrl part_lllrlrrllrrrlrrlrr

theorem part_lllrlrrllrrrlrrl : start.l.l.l.r.l.r.r.l.l.r.r.r.l.r.r.l.ok :=
  Work.join start.l.l.l.r.l.r.r.l.l.r.r.r.l.r.r.l (by decide +kernel) part_lllrlrrllrrrlrrll part_lllrlrrllrrrlrrlr

theorem part_lllrlrrllrrrlrrr : start.l.l.l.r.l.r.r.l.l.r.r.r.l.r.r.r.ok := by
  apply Work.checked _ 0x7b0b63b1c39ee1c3ad176c3e03a9d91e670eb670e01d9c6ce06de19ce89cd9b0ec3c7839b4d87366c1e3c03cf163ce1d62f87801e3b66e0761eb43d81d9d35b03d983a9d81b92f19ce60f25cb9b46ec0db8e03b1cec361d3a366c1b93c876366c6ce1ad68d6c0f1cd6370dce800fc4e5e23c9e479c3dd1d838036bb5b07369b60753b076ccd0dad99b3039c07966c766c3a63c7c0e6b4d9ac1d9b6078f000
  decide +kernel

theorem part_lllrlrrllrrrlrr : start.l.l.l.r.l.r.r.l.l.r.r.r.l.r.r.ok :=
  Work.join start.l.l.l.r.l.r.r.l.l.r.r.r.l.r.r (by decide +kernel) part_lllrlrrllrrrlrrl part_lllrlrrllrrrlrrr

theorem part_lllrlrrllrrrlr : start.l.l.l.r.l.r.r.l.l.r.r.r.l.r.ok :=
  Work.join start.l.l.l.r.l.r.r.l.l.r.r.r.l.r (by decide +kernel) part_lllrlrrllrrrlrl part_lllrlrrllrrrlrr

theorem part_lllrlrrllrrrl : start.l.l.l.r.l.r.r.l.l.r.r.r.l.ok :=
  Work.join start.l.l.l.r.l.r.r.l.l.r.r.r.l (by decide +kernel) part_lllrlrrllrrrll part_lllrlrrllrrrlr
