module

public import PeakReview.Proofs.BoxExtended.Part006

/-! Appendix B, extended tree. Each hexadecimal instruction word describes one subtree
in preorder, low bit first. Its leaves are checked by reduction. This file covers
7515 leaves, numbered 53822 through 61336 from left to right. -/

@[expose] public section

namespace StatePeaks.Proof.FastBox.Direct.ExtendedProof

set_option maxHeartbeats 12000000
set_option maxRecDepth 16384

theorem pass_llllllrlrrrlrlllll : extended.l.l.l.l.l.l.r.l.r.r.r.l.r.l.l.l.l.l.ok := by
  apply Task.checked _ 0x6cd8d9b360d8e99b51ccd726a18d74c6e617388e5b3635b0e71b81b35a1adc6c729cb64386b4d68cd69ad1ad35a0d35aad510d6ce1d86c7336a68d7309b638b646cda366d0d9b1b38366359b26a9b4e9351ad93535b26a18da66d31ccd85b3620
  decide +kernel

theorem pass_llllllrlrrrlrllllr : extended.l.l.l.l.l.l.r.l.r.r.r.l.r.l.l.l.l.r.ok := by
  apply Task.checked _ 0x1e4e5ce36c0ee49b4b5ce1ac738d980d7368dc1ce37839c6cd81d698d59ab9680f647b921b96e370d837969039d1e36c1ce8e6d0738e6c367381d8eb60e6c63c7a1b8c3b1d986cd31d8ecd8366c60d6cc6b1b3b1b0d661ad93635b3361ac06d368db1b90e9c6d368399b361ae60dc59a6b346acb659a1ab968d5a81bc2f1b618da6d86f06cd8e7039725e3d0db18c6e370e6c639c730d99ad8e61b331b36c36603c6c71b63723706d8db0db1b60d9b1ce06ab59a63b169e2d1cb4e5a00
  decide +kernel

theorem pass_llllllrlrrrlrllll : extended.l.l.l.l.l.l.r.l.r.r.r.l.r.l.l.l.l.ok :=
  Task.join extended.l.l.l.l.l.l.r.l.r.r.r.l.r.l.l.l.l pass_llllllrlrrrlrlllll pass_llllllrlrrrlrllllr

theorem pass_llllllrlrrrlrlllr : extended.l.l.l.l.l.l.r.l.r.r.r.l.r.l.l.l.r.ok := by
  apply Task.checked _ 0x736c39ad9c0d9b3c1b98d9c6b603d1e86d730dadb1c035cc6cd8db1c1b398db1b1b6381b58da6ccd98366cd1cb64e71b1b3600dc6d986d8738d6ce0dc1b63b0d8db1d86872e71b1cb60d9b360e5ce363c6c1b35a0dad1c6ccd986cd86d68e3671b4e836606d8ce63731c6c3a6674cc366731b361b31b363670e66c3661b34d8d366c6b4680
  decide +kernel

theorem pass_llllllrlrrrlrlll : extended.l.l.l.l.l.l.r.l.r.r.r.l.r.l.l.l.ok :=
  Task.join extended.l.l.l.l.l.l.r.l.r.r.r.l.r.l.l.l pass_llllllrlrrrlrllll pass_llllllrlrrrlrlllr

theorem pass_llllllrlrrrlrllrll : extended.l.l.l.l.l.l.r.l.r.r.r.l.r.l.l.r.l.l.ok := by
  apply Task.checked _ 0x6dc6e0f0db3636e06d835ccd9b06d873366d1b63673036c0f2798793cc1e71ce1c36cd83ce371b83c86d6c0367386cdc1ad8da1b36369b439c6cda0d9b1ad81b366c36c3670d9b1b636c1ccda6d06d3a06cd8dc39b1ce0e99ad31b360e6e1b39c1e39c1b58dac36c6d81ad3a35a6b43a674c0dc6e1b8dc1b36366c1b3635a1b4e6c369b360e6e1b37036cd1b36686da39b340d69ad00
  decide +kernel

theorem pass_llllllrlrrrlrllrlr : extended.l.l.l.l.l.l.r.l.r.r.r.l.r.l.l.r.l.r.ok := by
  apply Task.checked _ 0x78f90ddc61be36c37803ce0e5b386ce366c1cb670d9b987636e06d8db30db1ad9a01ce38e71ce0dc7386ce7035e3c1b9e06bb1d839763b01b6635b30d7386ba6c0db31ad986b71b0d6ce36006d6e237c2db1b3706f00f26e339c707973c139c6cdc1f06ce6c399b4d839c737000
  decide +kernel

theorem pass_llllllrlrrrlrllrl : extended.l.l.l.l.l.l.r.l.r.r.r.l.r.l.l.r.l.ok :=
  Task.join extended.l.l.l.l.l.l.r.l.r.r.r.l.r.l.l.r.l pass_llllllrlrrrlrllrll pass_llllllrlrrrlrllrlr

theorem pass_llllllrlrrrlrllrr : extended.l.l.l.l.l.l.r.l.r.r.r.l.r.l.l.r.r.ok := by
  apply Task.checked _ 0x73c371ba0f38369b3986b635c6cd81cdb436c739680db38761b670f06b66cd836e0d6cd9b06d81e4f30f27983cb9c386d9b07c73870db3601cd8e366ac6d8366c6d86cd8da0d6c71ad386cdb0e8d9c0d9c731b34d4d9a6366c1b638d9b0d699ad31b36073636c366c366c6b0d9b1cd86e361b363600
  decide +kernel

theorem pass_llllllrlrrrlrllr : extended.l.l.l.l.l.l.r.l.r.r.r.l.r.l.l.r.ok :=
  Task.join extended.l.l.l.l.l.l.r.l.r.r.r.l.r.l.l.r pass_llllllrlrrrlrllrl pass_llllllrlrrrlrllrr

theorem pass_llllllrlrrrlrll : extended.l.l.l.l.l.l.r.l.r.r.r.l.r.l.l.ok :=
  Task.join extended.l.l.l.l.l.l.r.l.r.r.r.l.r.l.l pass_llllllrlrrrlrlll pass_llllllrlrrrlrllr

theorem pass_llllllrlrrrlrlrll : extended.l.l.l.l.l.l.r.l.r.r.r.l.r.l.r.l.l.ok := by
  apply Task.checked _ 0x1b370e71ce0dc35a6e361ad39c6cc1ae635cc0d9cc7339c1b1d4d5a8c39738e741b635b078e6339d86cc73c37183a66e361b4cdb26c0738dc39c74e836c6d0d59aae59a1d4ea039d1ce8738e706cc72d39c6cc35a72d0d731ad074ce9c39730d8d5a991ce8e7439d1ce835b1b439d86cc78f3836c61cb4e9d1acc1b4cdb26c396cc0e9c74e8733a706d386ab659a356a3a980e5b26a7333a6d1365a1ab64d4d99b4e26ca0
  decide +kernel

theorem pass_llllllrlrrrlrlrlr : extended.l.l.l.l.l.l.r.l.r.r.r.l.r.l.r.l.r.ok := by
  apply Task.checked _ 0x1b3371b0d99b360e6c6d8e706cd8d9b1b0359b3361acd9a1b63671b0d9a6ccd80d9a6d1b38d9c3666c86d3635a6cc6ad40
  decide +kernel

theorem pass_llllllrlrrrlrlrl : extended.l.l.l.l.l.l.r.l.r.r.r.l.r.l.r.l.ok :=
  Task.join extended.l.l.l.l.l.l.r.l.r.r.r.l.r.l.r.l pass_llllllrlrrrlrlrll pass_llllllrlrrrlrlrlr

theorem pass_llllllrlrrrlrlrrl : extended.l.l.l.l.l.l.r.l.r.r.r.l.r.l.r.r.l.ok := by
  apply Task.checked _ 0x1b70d8db86e366e0399b8dc1b86ce36c6d839b1b39d00e9b7074d738db40771c366cd83b9c37381ba38da6d1b4dcc00e71cd8738738e6c371ce8738e740738e70dc738366c35c9ae706d35c873a3a7439c74e80738d9b0e71b60e71b361cda366e439b51b36cc039c738738e706cd8db06b9e0d73c0d7386b9d03726d91b6636cc1b64da8db26d900396cc733661ba38d9b61c39c71b636c381b339c63667330e71b1b39c36c398733635b1b61b00
  decide +kernel

theorem pass_llllllrlrrrlrlrrr : extended.l.l.l.l.l.l.r.l.r.r.r.l.r.l.r.r.r.ok := by
  apply Task.checked _ 0x1b70d9b360e6e1b63a6e039b361b4e66c1cd9b0db1b33980d9b1b361b38dc70e678738e06cd6366b0d9cc733986cd8d9b00
  decide +kernel

theorem pass_llllllrlrrrlrlrr : extended.l.l.l.l.l.l.r.l.r.r.r.l.r.l.r.r.ok :=
  Task.join extended.l.l.l.l.l.l.r.l.r.r.r.l.r.l.r.r pass_llllllrlrrrlrlrrl pass_llllllrlrrrlrlrrr

theorem pass_llllllrlrrrlrlr : extended.l.l.l.l.l.l.r.l.r.r.r.l.r.l.r.ok :=
  Task.join extended.l.l.l.l.l.l.r.l.r.r.r.l.r.l.r pass_llllllrlrrrlrlrl pass_llllllrlrrrlrlrr

theorem pass_llllllrlrrrlrl : extended.l.l.l.l.l.l.r.l.r.r.r.l.r.l.ok :=
  Task.join extended.l.l.l.l.l.l.r.l.r.r.r.l.r.l pass_llllllrlrrrlrll pass_llllllrlrrrlrlr

theorem pass_llllllrlrrrlrr : extended.l.l.l.l.l.l.r.l.r.r.r.l.r.r.ok := by
  apply Task.checked _ 0x7c737079c0db36b40f3c371ba0f381ae9e46b4d7203d1c6ce70e66cd0dc6e1b8e7806e3746b4d7206d933a6c798db81b5c363c61b8dd83a6d86f00d9ae4d4e5e27280ddad1e41bb5a381e71e3d04e672e4e5c8d9b1ce39c03ce3d1c27969d8a6cb500
  decide +kernel

theorem pass_llllllrlrrrlr : extended.l.l.l.l.l.l.r.l.r.r.r.l.r.ok :=
  Task.join extended.l.l.l.l.l.l.r.l.r.r.r.l.r pass_llllllrlrrrlrl pass_llllllrlrrrlrr

theorem pass_llllllrlrrrl : extended.l.l.l.l.l.l.r.l.r.r.r.l.ok :=
  Task.join extended.l.l.l.l.l.l.r.l.r.r.r.l pass_llllllrlrrrll pass_llllllrlrrrlr

theorem pass_llllllrlrrrrlllll : extended.l.l.l.l.l.l.r.l.r.r.r.r.l.l.l.l.l.ok := by
  apply Task.checked _ 0x1cd6ac33c63999a3672b39961b86d68e1b3636350d69ad1b86a6a9b2b4d635a6b0d935435ab1aad950
  decide +kernel

theorem pass_llllllrlrrrrllllrl : extended.l.l.l.l.l.l.r.l.r.r.r.r.l.l.l.l.r.l.ok := by
  apply Task.checked _ 0x1b5a6b4365c9cb4736b4d438dc639b56a19b8c0
  decide +kernel

theorem pass_llllllrlrrrrllllrrlll : extended.l.l.l.l.l.l.r.l.r.r.r.r.l.l.l.l.r.r.l.l.l.ok := by
  apply Task.checked _ 0x6b6369b1b60d6c63cb1d1ab3563659b2c1ab661ad9a2399ad1b26ba59ca638c397272d1ba3398d991cccd63664d59ab1ac9b1b386cd88395a6b1aad35a0
  decide +kernel

theorem pass_llllllrlrrrrllllrrllrl : extended.l.l.l.l.l.l.r.l.r.r.r.r.l.l.l.l.r.r.l.l.r.l.ok := by
  apply Task.checked _ 0x1ab3969a8d966b8b0db560da6c6e0da6c6e1b0d9969b2c72cd1b63566c1b339a1b339a2395a9ad1aad58d686b61ad89ab3653a3a435a6a73393946ccd93664e99c6cc6ce20
  decide +kernel

theorem pass_llllllrlrrrrllllrrllrrl : extended.l.l.l.l.l.l.r.l.r.r.r.r.l.l.l.l.r.r.l.l.r.r.l.ok := by
  apply Task.checked _ 0x1cce4e5c8db5619b8c6db0cdc60ec671ac7338d61ad35a3969cb43969acd6359ac0d8d9ad35a1d666a1b0d5a9ad35a1ad35ac7606c6d58ea8d80
  decide +kernel

theorem pass_llllllrlrrrrllllrrllrrr : extended.l.l.l.l.l.l.r.l.r.r.r.r.l.l.l.l.r.r.l.l.r.r.r.ok := by
  apply Task.checked _ 0x6cd8d69ad1b3398d99cc1d9c3b0eb475a06d9d3a035b1ab399a6c8d9b0dad80eb760ec35bb076076c71b6381acd4d69ad0d9c6ce1bacd60e3670dd66b071b3806b3698d66cc3ac760cd9ad35a1d9c6ce01d6e8761ad8e0ed8e3b10d5a9ad35a1b38d9c37561c6ce1b8e3603599c9b19b563b2c0366c6b47335a1b3a5d279723398d6c3cb919cc6b606367a5d230d9d2e93a66c6b61ad8e0c6cf2980
  decide +kernel

theorem pass_llllllrlrrrrllllrrllrr : extended.l.l.l.l.l.l.r.l.r.r.r.r.l.l.l.l.r.r.l.l.r.r.ok :=
  Task.join extended.l.l.l.l.l.l.r.l.r.r.r.r.l.l.l.l.r.r.l.l.r.r pass_llllllrlrrrrllllrrllrrl pass_llllllrlrrrrllllrrllrrr

theorem pass_llllllrlrrrrllllrrllr : extended.l.l.l.l.l.l.r.l.r.r.r.r.l.l.l.l.r.r.l.l.r.ok :=
  Task.join extended.l.l.l.l.l.l.r.l.r.r.r.r.l.l.l.l.r.r.l.l.r pass_llllllrlrrrrllllrrllrl pass_llllllrlrrrrllllrrllrr

theorem pass_llllllrlrrrrllllrrll : extended.l.l.l.l.l.l.r.l.r.r.r.r.l.l.l.l.r.r.l.l.ok :=
  Task.join extended.l.l.l.l.l.l.r.l.r.r.r.r.l.l.l.l.r.r.l.l pass_llllllrlrrrrllllrrlll pass_llllllrlrrrrllllrrllr

theorem pass_llllllrlrrrrllllrrlr : extended.l.l.l.l.l.l.r.l.r.r.r.r.l.l.l.l.r.r.l.r.ok := by
  apply Task.checked _ 0x73a71d3a0e36b35a6a1c36ce9c1c6da8c3659b1b56a397272d1b398d9b03c1ab3636c6acd961c0f1966c6e668e3706acd8e99b06b63ac675a3c1e326d8d90d9ad8d4e9a80d6b4d6872d35a366c9b39036d19b31b3274d56ac38e670e6711d336358d64d6a6d1cda1ad86b621d35ad35036d1c6cc6cc9ace399c36711b3635b0d6c4d9ad86c86d5a8d59ad3506b4d68e6c0
  decide +kernel

theorem pass_llllllrlrrrrllllrrl : extended.l.l.l.l.l.l.r.l.r.r.r.r.l.l.l.l.r.r.l.ok :=
  Task.join extended.l.l.l.l.l.l.r.l.r.r.r.r.l.l.l.l.r.r.l pass_llllllrlrrrrllllrrll pass_llllllrlrrrrllllrrlr
