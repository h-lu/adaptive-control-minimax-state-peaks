module

public import PeakReview.Proofs.BoxSmall.Part023

/-! Appendix B, small tree. Each hexadecimal instruction word describes one subtree
in preorder, low bit first. Its leaves are checked by reduction. This file covers
7487 leaves, numbered 184815 through 192301 from left to right. -/

@[expose] public section

namespace StatePeaks.Proof.FastBox.Direct.SmallProof

set_option maxHeartbeats 12000000
set_option maxRecDepth 16384

theorem pass_llrlllllrrrlrllrlllrrllrlrrllrrrlrl : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.l.l.r.l.r.r.l.l.r.r.r.l.r.l.ok := by
  apply Task.checked _ 0x1d2e4e96335a6a6b34d9a1d8f0f1e03666b63672c0d699ab365b2358766c0d999ace6366c366b1ce0f161ab9672c72ce581ab96738c68eb4d80ea7669874eb074ea3d03719b8c6e337186d8d8d8e9b356a1c3669b1cd68e06b4d9b19b0d69b3360d69accd86b4d66c03b86749d98ba474b361b33663666c39b1c6cc6ccd839b1c6ce1b38e1b36370d6c366c700d6b4d1d87989d663a3a91b31b33663666cc36671ce386ce367035a6cd86b35c1ad35b0e6b406b4d365b26cce391b2e4ec71c80
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrllrlrrllrrrlrr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.l.l.r.l.r.r.l.l.r.r.r.l.r.r.ok := by
  apply Task.checked _ 0x6b98ec3b1d83cb19b35a6a35b3073369d074cd6ac6d0d7380e9674f30e9d03969cb46cce6366721b33663666b0d99ce386ccd9c03a71c9d8e3b11e961ad353969cb4359a6cd1b3363666c03b1d1d8e1ad9c3b0ec706e9d1d21ad35a366727334359ac6b361b3366359b301cb3638d59ab1ab365c80
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrllrlrrllrrrlr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.l.l.r.l.r.r.l.l.r.r.r.l.r.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.l.l.r.l.r.r.l.l.r.r.r.l.r pass_llrlllllrrrlrllrlllrrllrlrrllrrrlrl pass_llrlllllrrrlrllrlllrrllrlrrllrrrlrr

theorem pass_llrlllllrrrlrllrlllrrllrlrrllrrrl : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.l.l.r.l.r.r.l.l.r.r.r.l.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.l.l.r.l.r.r.l.l.r.r.r.l pass_llrlllllrrrlrllrlllrrllrlrrllrrrll pass_llrlllllrrrlrllrlllrrllrlrrllrrrlr

theorem pass_llrlllllrrrlrllrlllrrllrlrrllrrrr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.l.l.r.l.r.r.l.l.r.r.r.r.ok := by
  apply Task.checked _ 0x1e98e8e93d2cd8c747662368
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrllrlrrllrrr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.l.l.r.l.r.r.l.l.r.r.r.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.l.l.r.l.r.r.l.l.r.r.r pass_llrlllllrrrlrllrlllrrllrlrrllrrrl pass_llrlllllrrrlrllrlllrrllrlrrllrrrr

theorem pass_llrlllllrrrlrllrlllrrllrlrrllrr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.l.l.r.l.r.r.l.l.r.r.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.l.l.r.l.r.r.l.l.r.r pass_llrlllllrrrlrllrlllrrllrlrrllrrl pass_llrlllllrrrlrllrlllrrllrlrrllrrr

theorem pass_llrlllllrrrlrllrlllrrllrlrrllr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.l.l.r.l.r.r.l.l.r.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.l.l.r.l.r.r.l.l.r pass_llrlllllrrrlrllrlllrrllrlrrllrl pass_llrlllllrrrlrllrlllrrllrlrrllrr

theorem pass_llrlllllrrrlrllrlllrrllrlrrll : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.l.l.r.l.r.r.l.l.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.l.l.r.l.r.r.l.l pass_llrlllllrrrlrllrlllrrllrlrrlll pass_llrlllllrrrlrllrlllrrllrlrrllr

theorem pass_llrlllllrrrlrllrlllrrllrlrrlrlll : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.l.l.r.l.r.r.l.r.l.l.l.ok := by
  apply Task.checked _ 0x6b4d8e66e1d86b6386ccd9b43b0ec7079c3a3a4ed3619d20
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrllrlrrlrllrll : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.l.l.r.l.r.r.l.r.l.l.r.l.l.ok := by
  apply Task.checked _ 0x1ad8e3b13b361d1d88ec59d2c3969cb46ccd98d99b06ccd98d99b0d99b1b386ce380d69a6acd58e59cb03669b1ab5366c6c8d9726b8e3906b69b40ed361d1d275a62e91d2cd87368e3663671b30d6c6b61b1b361b363635b03666c6b61b363b06cce635b0d6c7601b3365c9ae38e472e4ec581ad34d9c71b26cd8e3b1c1d8e393a71d20eb63580
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrllrlrrlrllrlr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.l.l.r.l.r.r.l.r.l.l.r.l.r.ok := by
  apply Task.checked _ 0x1ccd3668d99b1ccd8366c6c6b6386ccdb0ec35b1c0e6ad4d69ad03672c72ce586d9ab03659b2e472e4e5873566b4d41b3636d0371c7386ce387368dd0d70d9b1e06ccda6d0ec3b1d0d5ad8d6c1d8766c3a06ad4d69ad0d99c9b3391b6c33663719b301cb3968d9a35ab51ab53666c6c81b8e393c71c8e9674b0d9ad351ccd353666c6cce035a66d35b00
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrllrlrrlrllrl : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.l.l.r.l.r.r.l.r.l.l.r.l.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.l.l.r.l.r.r.l.r.l.l.r.l pass_llrlllllrrrlrllrlllrrllrlrrlrllrll pass_llrlllllrrrlrllrlllrrllrlrrlrllrlr

theorem pass_llrlllllrrrlrllrlllrrllrlrrlrllrr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.l.l.r.l.r.r.l.r.l.l.r.r.ok := by
  apply Task.checked _ 0x6bb1674b1ad0ecc3acc4d74b3a58d687476623b31674b0
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrllrlrrlrllr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.l.l.r.l.r.r.l.r.l.l.r.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.l.l.r.l.r.r.l.r.l.l.r pass_llrlllllrrrlrllrlllrrllrlrrlrllrl pass_llrlllllrrrlrllrlllrrllrlrrlrllrr

theorem pass_llrlllllrrrlrllrlllrrllrlrrlrll : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.l.l.r.l.r.r.l.r.l.l.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.l.l.r.l.r.r.l.r.l.l pass_llrlllllrrrlrllrlllrrllrlrrlrlll pass_llrlllllrrrlrllrlllrrllrlrrlrllr

theorem pass_llrlllllrrrlrllrlllrrllrlrrlrlrl : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.l.l.r.l.r.r.l.r.l.r.l.ok := by
  apply Task.checked _ 0x766c3a3a4ecc5d23a59b0d9b1cb39721b6ad41b363706b4d68db60d9b072e4e5c8ec5c9d8ba436c6b4d4d99a6b40d9b1cd6c0d9cb1ad1b63566ac1ae6c072ce58d68d5a9ab51b2d93671c835b4da0d99ad8d6c1d8359b1b1b336364d9c6c6ce0d71c726b638ec41ad6c6b41ab9672c72ce583b300
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrllrlrrlrlrrlllll : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.l.l.r.l.r.r.l.r.l.r.r.l.l.l.l.l.ok := by
  apply Task.checked _ 0x1d8b3a58d68d99b1b3361b3638d9c3671c1b363c35b1c3667361d876380
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrllrlrrlrlrrllllr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.l.l.r.l.r.r.l.r.l.r.r.l.l.l.l.r.ok := by
  apply Task.checked _ 0x1b34d8d99b1b26ce3636706b8e3935b1c720d6b635a0d72ce58e59cb07660d69a6cd8e35b1c399b8761d8e0ec71d89d8e8e9079672c6b41ae5c9cb1b343b3035d2e4e9631d9875989d663a3a43a6cd69ad071cdb0e1cd9ab0e36c706b4d4d69ad0e5a72d1b33663666c0dc366ac6acd961b0d5a9ad351ab5366c6c86c6d368d81ad35359a6cd0ec5e23635b1ad86e0d59ab19b1b36370366c6cd86cd639c1a6d361cb39639672c3a6cd581b3c63366369b1cda00
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrllrlrrlrlrrllll : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.l.l.r.l.r.r.l.r.l.r.r.l.l.l.l.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.l.l.r.l.r.r.l.r.l.r.r.l.l.l.l pass_llrlllllrrrlrllrlllrrllrlrrlrlrrlllll pass_llrlllllrrrlrllrlllrrllrlrrlrlrrllllr

theorem pass_llrlllllrrrlrllrlllrrllrlrrlrlrrlllrl : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.l.l.r.l.r.r.l.r.l.r.r.l.l.l.r.l.ok := by
  apply Task.checked _ 0x1b3366cb1b3960f383b4d8743572ce5c8e59cb07661d69b0e83ad361d1d275a62e90db619b8c6da33661b56a3566b4d4363a6d1c36c6b61b1b381b3563566cb0dc39b1b0da6d1b1b360d9726ce391cb939721cd9ad3506d3636d06b635a39ad835b00
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrllrlrrlrlrrlllrrll : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.l.l.r.l.r.r.l.r.l.r.r.l.l.l.r.r.l.l.ok := by
  apply Task.checked _ 0x1ae4d68d99b31b33660ecc7587663ac0dc35a6b472e4e5a1b3363666c3671b31b33606e835a6b46ccd98d6730758ec3ac7606e1ab535a6a365b26ce390dc0d66cc6b3661acd99b0d673360758eb0eb47a06e9d0e974e81b8cd98d99b0e6b471b38738e3670366c6ce1b36361ad8d9b0d6c76036c6b4d4d69ad01acd98d66cc359b386b36703b1e1e2374c6e9d03666c6c9b38d8d9c1ad38e4d69c7486d8d5a9ad35a00
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrllrlrrlrlrrlllrrlr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.l.l.r.l.r.r.l.r.l.r.r.l.l.l.r.r.l.r.ok := by
  apply Task.checked _ 0x1b6356a6b4d6838e6cd69ad070db1ab535a6b41c736ad43835a6b472d39686cce4e6723666cc6ccd981b86cd69ad0e5a6b46cce6366720d86b4d68e5a72d0e5c9cb91b33663666cc0dc366b4d686b4d4d99a6cd06c0
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrllrlrrlrlrrlllrrl : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.l.l.r.l.r.r.l.r.l.r.r.l.l.l.r.r.l.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.l.l.r.l.r.r.l.r.l.r.r.l.l.l.r.r.l pass_llrlllllrrrlrllrlllrrllrlrrlrlrrlllrrll pass_llrlllllrrrlrllrlllrrllrlrrlrlrrlllrrlr

theorem pass_llrlllllrrrlrllrlllrrllrlrrlrlrrlllrrrl : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.l.l.r.l.r.r.l.r.l.r.r.l.l.l.r.r.r.l.ok := by
  apply Task.checked _ 0x74ba4e96335e266c6d358db06b36399b06ccd98d9a66d8d835b1ad981d6c3d0f47a03666b638ec70d6e1d87623b1749e62c0d666b63b0d69c35b1d874e83d161e59cb1ad03599ad4d666acd58d0d69ad69835a6b678c61d3b303d146aecd87476275a6c3a3a474b3a581ae9d874e874e8c63b34d80
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrllrlrrlrlrrlllrrrrll : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.l.l.r.l.r.r.l.r.l.r.r.l.l.l.r.r.r.r.l.l.ok := by
  apply Task.checked _ 0x75a68ba4ecc58d9a35b1ad86c6cd86cd8d8d9b06acd9639672e436d58366c6e0d69ad1b686b606cd8cdb1b0d738366731d836699ab3631ad9b06b598ec03666b8e3935b1c723b172762c0
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrllrlrrlrlrrlllrrrrlrl : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.l.l.r.l.r.r.l.r.l.r.r.l.l.l.r.r.r.r.l.r.l.ok := by
  apply Task.checked _ 0x74b3a58d68d9b1c6ce1b38d86d368dc366c366c7606ccdb0ec35b1c3666d368761e70e80
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrllrlrrlrlrrlllrrrrlrrll : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.l.l.r.l.r.r.l.r.l.r.r.l.l.l.r.r.r.r.l.r.r.l.l.ok := by
  apply Task.checked _ 0x6ccd8d99b0d9c6ce1ace0e71ce1ce8f036c74e8d69d039672c72ce587366ac0d9726ce391ac6d8d7486d3639ad035b1ad86b4f06b635b0e9d81e8b1ad35a35c9ae43a74763b01cb93c58d9a356a6b4d46ad4d66c6c81d38e4e9c6335a6a6b4d6874b0d69a6cd8d9cb00
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrllrlrrlrlrrlllrrrrlrrlr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.l.l.r.l.r.r.l.r.l.r.r.l.l.l.r.r.r.r.l.r.r.l.r.ok := by
  apply Task.checked _ 0x1ab35a6b43969cb46ccd98d99b03636ac6cd586c366b4d46ad4d9a6c86c6d368d8397272d1b8cd98dc66cc1b638d98d99b0da69b1b38733636701cdab506ad4d9a6c8d9726ce390db6072d353666c73360d99c6c9b3638d6c7039b56a0d6c6b61bb00
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrllrlrrlrlrrlllrrrrlrrl : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.l.l.r.l.r.r.l.r.l.r.r.l.l.l.r.r.r.r.l.r.r.l.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.l.l.r.l.r.r.l.r.l.r.r.l.l.l.r.r.r.r.l.r.r.l pass_llrlllllrrrlrllrlllrrllrlrrlrlrrlllrrrrlrrll pass_llrlllllrrrlrllrlllrrllrlrrlrlrrlllrrrrlrrlr

theorem pass_llrlllllrrrlrllrlllrrllrlrrlrlrrlllrrrrlrrr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.l.l.r.l.r.r.l.r.l.r.r.l.l.l.r.r.r.r.l.r.r.r.ok := by
  apply Task.checked _ 0x1ad34d9c71ae386cd8ec3b1c1d8e3b13b1d1d20ece58d6835cb9397236687660d99ab9b0ec3b1c35b4da1d879c3a0ecd1749d98ba41d9a6c1aec59d2c6b43a83d2ce9631d4766276698e8e90
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrllrlrrlrlrrlllrrrrlrr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.l.l.r.l.r.r.l.r.l.r.r.l.l.l.r.r.r.r.l.r.r.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.l.l.r.l.r.r.l.r.l.r.r.l.l.l.r.r.r.r.l.r.r pass_llrlllllrrrlrllrlllrrllrlrrlrlrrlllrrrrlrrl pass_llrlllllrrrlrllrlllrrllrlrrlrlrrlllrrrrlrrr

theorem pass_llrlllllrrrlrllrlllrrllrlrrlrlrrlllrrrrlr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.l.l.r.l.r.r.l.r.l.r.r.l.l.l.r.r.r.r.l.r.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.l.l.r.l.r.r.l.r.l.r.r.l.l.l.r.r.r.r.l.r pass_llrlllllrrrlrllrlllrrllrlrrlrlrrlllrrrrlrl pass_llrlllllrrrlrllrlllrrllrlrrlrlrrlllrrrrlrr

theorem pass_llrlllllrrrlrllrlllrrllrlrrlrlrrlllrrrrl : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.l.l.r.l.r.r.l.r.l.r.r.l.l.l.r.r.r.r.l.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.l.l.r.l.r.r.l.r.l.r.r.l.l.l.r.r.r.r.l pass_llrlllllrrrlrllrlllrrllrlrrlrlrrlllrrrrll pass_llrlllllrrrlrllrlllrrllrlrrlrlrrlllrrrrlr

theorem pass_llrlllllrrrlrllrlllrrllrlrrlrlrrlllrrrrrl : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.l.l.r.l.r.r.l.r.l.r.r.l.l.l.r.r.r.r.r.l.ok := by
  apply Task.checked _ 0x766c3a3b13b4d874748ea59d2c3666cc6ccd87368e3663671b306cd8d8d9c3671b0da6c6e1b361ccd8ec035a66acd9723972738e40
  decide +kernel
