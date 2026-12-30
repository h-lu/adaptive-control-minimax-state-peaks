module

public import PeakReview.Proofs.BoxSmall.Part025

/-! Appendix B, small tree. Each hexadecimal instruction word describes one subtree
in preorder, low bit first. Its leaves are checked by reduction. This file covers
7930 leaves, numbered 200048 through 207977 from left to right. -/

@[expose] public section

namespace StatePeaks.Proof.FastBox.Direct.SmallProof

set_option maxHeartbeats 12000000
set_option maxRecDepth 16384

theorem pass_llrlllllrrrlrllrlllrrllrlrrlrlrrrrl : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.l.l.r.l.r.r.l.r.l.r.r.r.r.l.ok := by
  apply Task.checked _ 0x1b3635a39dc9b907b076378e393c5e20dd6073b9360f60e6f17278b907b01b335b8e59cb0761d9b0e86e71b343b0eb4d11d698ba4ecc583b34d835d2ce9635a1d43666e71ad0e8eb313b3587476623a9674b075a687a59b1ac3a036672e4e5c8e9674b03666d9b360f0ecd18db35a1e1d988ecc59d98b075a6c0
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrllrlrrlrlrrrrr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.l.l.r.l.r.r.l.r.l.r.r.r.r.r.ok := by
  apply Task.checked _ 0x1b9363668ec766c1bb07636cd960dd81d8ee4e5c83760ec6d972738e41bb406b4d8d9c6e1ae386d370f0d6c706b63b0ec4d6cd8747620d72ce58d6835738e4f19c8e59d2c1d660d69a7339b43b0d6c78366cd6c1d879b0e83b4d8747989d69b0e8e9079672c6b41aec5c9d8b1b343b300d99e2f13c5e23b31674b035a69cdad0f0ee1c39b672c1e1db0e83b34d87475275a68ba41e59b1ac0
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrllrlrrlrlrrrr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.l.l.r.l.r.r.l.r.l.r.r.r.r.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.l.l.r.l.r.r.l.r.l.r.r.r.r pass_llrlllllrrrlrllrlllrrllrlrrlrlrrrrl pass_llrlllllrrrlrllrlllrrllrlrrlrlrrrrr

theorem pass_llrlllllrrrlrllrlllrrllrlrrlrlrrr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.l.l.r.l.r.r.l.r.l.r.r.r.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.l.l.r.l.r.r.l.r.l.r.r.r pass_llrlllllrrrlrllrlllrrllrlrrlrlrrrl pass_llrlllllrrrlrllrlllrrllrlrrlrlrrrr

theorem pass_llrlllllrrrlrllrlllrrllrlrrlrlrr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.l.l.r.l.r.r.l.r.l.r.r.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.l.l.r.l.r.r.l.r.l.r.r pass_llrlllllrrrlrllrlllrrllrlrrlrlrrl pass_llrlllllrrrlrllrlllrrllrlrrlrlrrr

theorem pass_llrlllllrrrlrllrlllrrllrlrrlrlr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.l.l.r.l.r.r.l.r.l.r.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.l.l.r.l.r.r.l.r.l.r pass_llrlllllrrrlrllrlllrrllrlrrlrlrl pass_llrlllllrrrlrllrlllrrllrlrrlrlrr

theorem pass_llrlllllrrrlrllrlllrrllrlrrlrl : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.l.l.r.l.r.r.l.r.l.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.l.l.r.l.r.r.l.r.l pass_llrlllllrrrlrllrlllrrllrlrrlrll pass_llrlllllrrrlrllrlllrrllrlrrlrlr

theorem pass_llrlllllrrrlrllrlllrrllrlrrlrrl : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.l.l.r.l.r.r.l.r.r.l.ok := by
  apply Task.checked _ 0x6ccd9672e472ce960ecd0eb4d61d0d5cb93c5c8e966c1d9875a688eb4e1d1d27598ba436c6ad4e5a6a1c7368e1cd6c38d9c1ad353969a8d99b1b26ce36399c0dc35a6b61b8366ac72ce586e1cd8d81b2d4d99c6c8d9727638e439ad69a8369b46da0d6c6b4736c1b360d9c71c9ad8e3b11d8e393b17486cd69ad0e5a6a6ccd366681ad3636c6b6072ce58d68d9ab1ab3560d73600d9a6c6ce36364d9c71ae3835b1c726b638ec40
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrllrlrrlrrrl : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.l.l.r.l.r.r.l.r.r.r.l.ok := by
  apply Task.checked _ 0x1b66b0e8ec4ecd874748e9674b0dad1c6cc6e38d986d8d9b2c36371c366d1b1b381ad8d6c370d9b0d9b1b8760d9cb1b346d8d59ab07339c1b3369b43b00
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrllrlrrlrrrrllll : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.l.l.r.l.r.r.l.r.r.r.r.l.l.l.l.ok := by
  apply Task.checked _ 0x1b368d8d9c3671ae0d6c6b61b86cd86cd8dc35b0369b1cd686b61adc3b06b4d35b1b360ec35b361d80d5a9ad35a1cb4e5a3666cc6cce40e5c9ce391cb3a586d5a8d5a9cb4d40
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrllrlrrlrrrrlllrl : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.l.l.r.l.r.r.l.r.r.r.r.l.l.l.r.l.ok := by
  apply Task.checked _ 0x6ce363671c39c6c6b61b3638366c71d8e1ae6c3b0ec4366b4d686b4d68e5c9cb40
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrllrlrrlrrrrlllrr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.l.l.r.l.r.r.l.r.r.r.r.l.l.l.r.r.ok := by
  apply Task.checked _ 0x6cd69a8d69a9cb4d436369ad1c36ac6cd586c738e0e5a6b46ccd366686ccd8e670d9c6c6ce381b6c1b3563672c3706acd96a3659b2e436d8366c6e03666c6c9b38e3646b8e3935b1c78874d9ad35a06b635a39b6072ce58e59cb0e6cd583666d81b3638d6c70d9b1d876383b1c762763a3a4356a6b4d6872d3968d99b31b3360366c6b1b3563566ac0e5c9cb1b346acd69a8d5a9b363641b3369b40356a6b4d6872e4e5c8dc66cc6ccd980
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrllrlrrlrrrrlllr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.l.l.r.l.r.r.l.r.r.r.r.l.l.l.r.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.l.l.r.l.r.r.l.r.r.r.r.l.l.l.r pass_llrlllllrrrlrllrlllrrllrlrrlrrrrlllrl pass_llrlllllrrrlrllrlllrrllrlrrlrrrrlllrr

theorem pass_llrlllllrrrlrllrlllrrllrlrrlrrrrlll : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.l.l.r.l.r.r.l.r.r.r.r.l.l.l.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.l.l.r.l.r.r.l.r.r.r.r.l.l.l pass_llrlllllrrrlrllrlllrrllrlrrlrrrrllll pass_llrlllllrrrlrllrlllrrllrlrrlrrrrlllr

theorem pass_llrlllllrrrlrllrlllrrllrlrrlrrrrllr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.l.l.r.l.r.r.l.r.r.r.r.l.l.r.ok := by
  apply Task.checked _ 0x6ccd98d99b30e6d5a871b8c6db0e3660ec671b387338d9c1ab5356a3966ce390dc366d1b0d6c6b61b86cd80e9ab35a6b40e5a6a6ccd8d91b338d9366c71b8e0736ad40d99c9b3346d8cd98d99b06ce35c3671c3671b86b61b36381cd9ad35a06acd9639672c36d80
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrllrlrrlrrrrll : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.l.l.r.l.r.r.l.r.r.r.r.l.l.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.l.l.r.l.r.r.l.r.r.r.r.l.l pass_llrlllllrrrlrllrlllrrllrlrrlrrrrlll pass_llrlllllrrrlrllrlllrrllrlrrlrrrrllr

theorem pass_llrlllllrrrlrllrlllrrllrlrrlrrrrlr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.l.l.r.l.r.r.l.r.r.r.r.l.r.ok := by
  apply Task.checked _ 0x1b635a6b472e4e5c838e6b4d4d69a870db1ad35a397272d071cd9ab0e0d69ad1cb4e5a1b8cd98dc66cc39b35a6b41c736c387366ad438db1c06db06acd69ad0d99a6ccd1b33663666c0dc1ad35a3969cb43719b31b3361cd68e36639b1c6cc0db60d9ab1ab5366721b80
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrllrlrrlrrrrl : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.l.l.r.l.r.r.l.r.r.r.r.l.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.l.l.r.l.r.r.l.r.r.r.r.l pass_llrlllllrrrlrllrlllrrllrlrrlrrrrll pass_llrlllllrrrlrllrlllrrllrlrrlrrrrlr

theorem pass_llrlllllrrrlrllrlllrrllrlrrlrrrrrl : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.l.l.r.l.r.r.l.r.r.r.r.r.l.ok := by
  apply Task.checked _ 0x1d335d8e1e61e63b0733566cb91cb39720ecd835ad35a1d81d2cf9631d1e620d74b3a58e835d8e3a4ecd1748db07660d666ccd9727638e472d3a583ad360ecd8d687435d8e393b1748e9674b075987669b0e83b34d87475275a68ba41d9b1ac1aecc59d4b1ad0ecc0
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrllrlrrlrrrrrrl : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.l.l.r.l.r.r.l.r.r.r.r.r.r.l.ok := by
  apply Task.checked _ 0x72e4e5c8e966c3b1e1ce1d8f0e70763b8370eb475b07381cb39635a356a6b4d46cb64d99c6c8359b4da0d666cd8d9cb079c0e59b1ac7336364d99b1cce0d9c71c9ad8e3b1c06b5b1b3606ccd9672e472ce583b3600d99cb93c5e23b1749d8b9035a6c78e370d71c39b61e1ad8e0d6cd8761d89d69ad0e8f3106b9672c6b40
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrllrlrrlrrrrrrr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.l.l.r.l.r.r.l.r.r.r.r.r.r.r.ok := by
  apply Task.checked _ 0x78bc4e5e23a59d2c399b1cce61d8e39c3b1c7381b638db4366c399b86b60e59cb1acd86d8d59ab06cce6c1ad36369ad0db00d9a72d939723b1c727638e40e59b1ac7336364e71b1ce38366c71d8e1ae70ec3b181ad9b1b340
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrllrlrrlrrrrrr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.l.l.r.l.r.r.l.r.r.r.r.r.r.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.l.l.r.l.r.r.l.r.r.r.r.r.r pass_llrlllllrrrlrllrlllrrllrlrrlrrrrrrl pass_llrlllllrrrlrllrlllrrllrlrrlrrrrrrr

theorem pass_llrlllllrrrlrllrlllrrllrlrrlrrrrr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.l.l.r.l.r.r.l.r.r.r.r.r.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.l.l.r.l.r.r.l.r.r.r.r.r pass_llrlllllrrrlrllrlllrrllrlrrlrrrrrl pass_llrlllllrrrlrllrlllrrllrlrrlrrrrrr

theorem pass_llrlllllrrrlrllrlllrrllrlrrlrrrr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.l.l.r.l.r.r.l.r.r.r.r.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.l.l.r.l.r.r.l.r.r.r.r pass_llrlllllrrrlrllrlllrrllrlrrlrrrrl pass_llrlllllrrrlrllrlllrrllrlrrlrrrrr

theorem pass_llrlllllrrrlrllrlllrrllrlrrlrrr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.l.l.r.l.r.r.l.r.r.r.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.l.l.r.l.r.r.l.r.r.r pass_llrlllllrrrlrllrlllrrllrlrrlrrrl pass_llrlllllrrrlrllrlllrrllrlrrlrrrr

theorem pass_llrlllllrrrlrllrlllrrllrlrrlrr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.l.l.r.l.r.r.l.r.r.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.l.l.r.l.r.r.l.r.r pass_llrlllllrrrlrllrlllrrllrlrrlrrl pass_llrlllllrrrlrllrlllrrllrlrrlrrr

theorem pass_llrlllllrrrlrllrlllrrllrlrrlr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.l.l.r.l.r.r.l.r.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.l.l.r.l.r.r.l.r pass_llrlllllrrrlrllrlllrrllrlrrlrl pass_llrlllllrrrlrllrlllrrllrlrrlrr

theorem pass_llrlllllrrrlrllrlllrrllrlrrl : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.l.l.r.l.r.r.l.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.l.l.r.l.r.r.l pass_llrlllllrrrlrllrlllrrllrlrrll pass_llrlllllrrrlrllrlllrrllrlrrlr

theorem pass_llrlllllrrrlrllrlllrrllrlrrr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.l.l.r.l.r.r.r.ok := by
  apply Task.checked _ 0x1af3169d2c6d0ecc3ad31d0d74b3a58d687661d988e9674b0
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrllrlrr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.l.l.r.l.r.r.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.l.l.r.l.r.r pass_llrlllllrrrlrllrlllrrllrlrrl pass_llrlllllrrrlrllrlllrrllrlrrr

theorem pass_llrlllllrrrlrllrlllrrllrlr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.l.l.r.l.r.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.l.l.r.l.r pass_llrlllllrrrlrllrlllrrllrlrl pass_llrlllllrrrlrllrlllrrllrlrr

theorem pass_llrlllllrrrlrllrlllrrllrl : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.l.l.r.l.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.l.l.r.l pass_llrlllllrrrlrllrlllrrllrll pass_llrlllllrrrlrllrlllrrllrlr

theorem pass_llrlllllrrrlrllrlllrrllrrl : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.l.l.r.r.l.ok := by
  apply Task.checked _ 0x6e963399ad35a6a3738e41ada741ad6c7436c1d2e4ec58e8e669a9b3363666c1ae36359366c71ad8e03666b635b03599ab3658e59cb079c0798e8e9d0d74e3935b1c7623d2c1d69875a70e80e6762d3b16359a0
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrllrrrl : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.l.l.r.r.r.l.ok := by
  apply Task.checked _ 0x6d6335b63b06b61ae70ec1ad38d59ab1cb3960d7360d6d368741d3a3a4d72ce58e87476620
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrllrrrrll : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.l.l.r.r.r.r.l.l.ok := by
  apply Task.checked _ 0x1b5d38e9c18f4c3e58c760e99ae70ec35cc760dd38e466cd69ad0d66b34d981d336c6d681e58cd6ad46b59b035b63b00e9749dce318f30f4c7406bb1d1d386b9c35b0d6c781ba747481b3b1d1d8e87336ac6d60d73835b4e87606ba7474e80d72e4ec5c8e80
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrllrrrrlrll : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.l.l.r.r.r.r.l.r.l.l.ok := by
  apply Task.checked _ 0x763b0ec74366cd58d72c1e706b6743a0d798e8e90d99c9cce46db0cdc636d19b307338d9c3671ac359ab1b9721b86ce361ad3a36366c039674b1d1ab53666c6c8d9726ce38e40
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrllrrrrlrlr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.l.l.r.r.r.r.l.r.l.r.ok := by
  apply Task.checked _ 0x1aec743cc3731d83cb19acd6399a733439c726b635c35b1e01ccd9b1b3972074cd69cb4d472cd71c78e035b4db00e9749dd38e918f4c3e58c740d99cc6cce61b6ad438db618db561c6e306d8e36399c3a671b3835a6b1cb9396872e4d66c6b381b86b356a3738e4361acd3969ad0d9b38e70370d6c761b00ec71d26b670e8ec46e961cb93968dc66cc6ccd83666b1acd86ce8d8d9c3671b00
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrllrrrrlrl : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.l.l.r.r.r.r.l.r.l.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.l.l.r.r.r.r.l.r.l pass_llrlllllrrrlrllrlllrrllrrrrlrll pass_llrlllllrrrlrllrlllrrllrrrrlrlr

theorem pass_llrlllllrrrlrllrlllrrllrrrrlrr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.l.l.r.r.r.r.l.r.r.ok := by
  apply Task.checked _ 0x1ae9c74e0cd69ac72e4e5a1cce4d66c6b3603a66b35a6b435cce603cb19acd3969cb4359b38e701ccd9ab1e580
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrllrrrrlr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.l.l.r.r.r.r.l.r.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.l.l.r.r.r.r.l.r pass_llrlllllrrrlrllrlllrrllrrrrlrl pass_llrlllllrrrlrllrlllrrllrrrrlrr

theorem pass_llrlllllrrrlrllrlllrrllrrrrl : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.l.l.r.r.r.r.l.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.l.l.r.r.r.r.l pass_llrlllllrrrlrllrlllrrllrrrrll pass_llrlllllrrrlrllrlllrrllrrrrlr

theorem pass_llrlllllrrrlrllrlllrrllrrrrr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.l.l.r.r.r.r.r.ok := by
  apply Task.checked _ 0x1d2cf631d1e63a0e8
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrllrrrr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.l.l.r.r.r.r.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.l.l.r.r.r.r pass_llrlllllrrrlrllrlllrrllrrrrl pass_llrlllllrrrlrllrlllrrllrrrrr

theorem pass_llrlllllrrrlrllrlllrrllrrr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.l.l.r.r.r.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.l.l.r.r.r pass_llrlllllrrrlrllrlllrrllrrrl pass_llrlllllrrrlrllrlllrrllrrrr

theorem pass_llrlllllrrrlrllrlllrrllrr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.l.l.r.r.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.l.l.r.r pass_llrlllllrrrlrllrlllrrllrrl pass_llrlllllrrrlrllrlllrrllrrr

theorem pass_llrlllllrrrlrllrlllrrllr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.l.l.r.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.l.l.r pass_llrlllllrrrlrllrlllrrllrl pass_llrlllllrrrlrllrlllrrllrr

theorem pass_llrlllllrrrlrllrlllrrll : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.l.l.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.l.l pass_llrlllllrrrlrllrlllrrlll pass_llrlllllrrrlrllrlllrrllr

theorem pass_llrlllllrrrlrllrlllrrlr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.l.r.ok := by
  apply Task.checked _ 0x74e8e93b31d1d23b0
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrl : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.l.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.l pass_llrlllllrrrlrllrlllrrll pass_llrlllllrrrlrllrlllrrlr

theorem pass_llrlllllrrrlrllrlllrrrll : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.l.ok := by
  apply Task.checked _ 0x1d7a2f47a0c3afa260eb475a0
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrrlrlllll : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.l.l.l.l.ok := by
  apply Task.checked _ 0x1ad356b4d5acc3a6b60eb587a0d0e9ae9d19983af45987a0
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrrlrllllrll : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.l.l.l.r.l.l.ok := by
  apply Task.checked _ 0x7a3d0f44cf62f13398756c1f1574a8eb418ea59d2c69cb3963536c6b43667360da66d34760e59cb19ab535a6a3c5e21b3369ad06ccd6c63b035a7661d3a1d3a8c0
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrrlrllllrlrlll : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.l.l.l.r.l.r.l.l.l.ok := by
  apply Task.checked _ 0x1e8ace9d1d8f063a59d2c66cd35359b1b383c678835b31b335672c6835a6b3359b1b386b4d6c39c1a1ad35cb34c0
  decide +kernel
