module

public import PeakReview.Proofs.BoxSmall.Part031

/-! Appendix B, small tree. Each hexadecimal instruction word describes one subtree
in preorder, low bit first. Its leaves are checked by reduction. This file covers
7934 leaves, numbered 246902 through 254835 from left to right. -/

@[expose] public section

namespace StatePeaks.Proof.FastBox.Direct.SmallProof

set_option maxHeartbeats 12000000
set_option maxRecDepth 16384

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrllrlrlrllrlrllrrrrlrrr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.l.r.l.r.l.r.l.l.r.l.r.l.l.r.r.r.r.l.r.r.r.ok := by
  apply Task.checked _ 0x1d6cc3d0f47a0ceccd8766c1d99b0ecd818eb4c71d27598ba46b1b636363670d99b1b38366ac6c6c6cd8dc1b4cd8d9b035b1ad86b4ec1ad35b30e9d803d166766c3ad0eb61d6831ad3366c6c6b63873363b0d6c7074e393a74603d16675a3ad0eb475a0c752ce963396738c66d8d86d3639b41ad33698d7381ce33c4cd699ad3a18d699b36366c0d5ad31ad9b01d35b0e9d0f47a01aeb47a1e8f418d666ad98ec3b1d0d6b1d874e83d1603af45987a1e8f40
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrllrlrlrllrlrllrrrrlrr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.l.r.l.r.l.r.l.l.r.l.r.l.l.r.r.r.r.l.r.r.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.l.r.l.r.l.r.l.l.r.l.r.l.l.r.r.r.r.l.r.r pass_llrlllllrrrlrllrlllrrrlrlrllrlrllrlrlrllrlrllrrrrlrrl pass_llrlllllrrrlrllrlllrrrlrlrllrlrllrlrlrllrlrllrrrrlrrr

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrllrlrlrllrlrllrrrrlr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.l.r.l.r.l.r.l.l.r.l.r.l.l.r.r.r.r.l.r.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.l.r.l.r.l.r.l.l.r.l.r.l.l.r.r.r.r.l.r pass_llrlllllrrrlrllrlllrrrlrlrllrlrllrlrlrllrlrllrrrrlrl pass_llrlllllrrrlrllrlllrrrlrlrllrlrllrlrlrllrlrllrrrrlrr

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrllrlrlrllrlrllrrrrl : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.l.r.l.r.l.r.l.l.r.l.r.l.l.r.r.r.r.l.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.l.r.l.r.l.r.l.l.r.l.r.l.l.r.r.r.r.l pass_llrlllllrrrlrllrlllrrrlrlrllrlrllrlrlrllrlrllrrrrll pass_llrlllllrrrlrllrlllrrrlrlrllrlrllrlrlrllrlrllrrrrlr

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrllrlrlrllrlrllrrrrrl : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.l.r.l.r.l.r.l.l.r.l.r.l.l.r.r.r.r.r.l.ok := by
  apply Task.checked _ 0x74b9396335a6a6b4d686c3666b635b03599ab35631d9b03599b36366c366b1cd8361ab659cb1cb39606b678c63ad3580e9d9874e874e8f40d99b8c6ccdc61cd8d8e6cd5a870e671cd68e06b3666c359b360d69b3361ad366c03b874749d9a2e91d2cd86ccd98d99b0db1c6cc6ce39839c71b386ce386cd8d8d6c366c7600
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrllrlrlrllrlrllrrrrrrl : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.l.r.l.r.l.r.l.l.r.l.r.l.l.r.r.r.r.r.r.l.ok := by
  apply Task.checked _ 0x6cd36366ac6cd960d7360d5b4da1d835a69ab365c8e5c9ce390769b41ad6c6b43b035b39636687661da6279672c68ea3b310d99b31b33661cdab50e36d18e6d871b306d8d59ab0e39b1c369b471b38356a6b4d46ace7186e1b4da361b3635a370e71b00
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrllrlrlrllrlrllrrrrrrrl : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.l.r.l.r.l.r.l.l.r.l.r.l.l.r.r.r.r.r.r.r.l.ok := by
  apply Task.checked _ 0x6ccdc63666e30e69b1cd9ad35a0e1cdd3a0d8e6cd69ad070359ba7436361acdb19b06b4d69ad1d3a19b0d69d33a4cd80
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrllrlrlrllrlrllrrrrrrrrl : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.l.r.l.r.l.r.l.l.r.l.r.l.l.r.r.r.r.r.r.r.r.l.ok := by
  apply Task.checked _ 0x1ad356cd8e70e6b1ce0d0da6b678c60da6b9d1e1e8f061d35acc0
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrllrlrlrllrlrllrrrrrrrrrl : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.l.r.l.r.l.r.l.l.r.l.r.l.l.r.r.r.r.r.r.r.r.r.l.ok := by
  apply Task.checked _ 0x6b4d666b4c35a6b660d69ad69874eb034d66cc6b3661acd98d66cc1d63ac23ce1d1d89d9b0e8e91d2ce961b3398d99b0db19b31b33660d9c6ce1ae361ad8d9b0d69d803a761d3a1d3a3d066b366359b30d66cc6b3660ec7878f01b363636669b26ccd8d9c1ace3935a71ce00
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrllrlrlrllrlrllrrrrrrrrrr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.l.r.l.r.l.r.l.l.r.l.r.l.l.r.r.r.r.r.r.r.r.r.r.ok := by
  apply Task.checked _ 0x6cd8d99b0d6c6cd835b1b4ce61ad8d7303d1e87a235a6b46b935c8763b0eb1d6035b1c7386b638ec4762e4e961ad35a3969cb4399a72d1b3398d99b00d69d86b4e1ad3b0e9d069ad35a35c9ae43b1d1d8ec072ce58d68d59ab51ab53671c80
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrllrlrlrllrlrllrrrrrrrrr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.l.r.l.r.l.r.l.l.r.l.r.l.l.r.r.r.r.r.r.r.r.r.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.l.r.l.r.l.r.l.l.r.l.r.l.l.r.r.r.r.r.r.r.r.r pass_llrlllllrrrlrllrlllrrrlrlrllrlrllrlrlrllrlrllrrrrrrrrrl pass_llrlllllrrrlrllrlllrrrlrlrllrlrllrlrlrllrlrllrrrrrrrrrr

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrllrlrlrllrlrllrrrrrrrr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.l.r.l.r.l.r.l.l.r.l.r.l.l.r.r.r.r.r.r.r.r.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.l.r.l.r.l.r.l.l.r.l.r.l.l.r.r.r.r.r.r.r.r pass_llrlllllrrrlrllrlllrrrlrlrllrlrllrlrlrllrlrllrrrrrrrrl pass_llrlllllrrrlrllrlllrrrlrlrllrlrllrlrlrllrlrllrrrrrrrrr

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrllrlrlrllrlrllrrrrrrr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.l.r.l.r.l.r.l.l.r.l.r.l.l.r.r.r.r.r.r.r.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.l.r.l.r.l.r.l.l.r.l.r.l.l.r.r.r.r.r.r.r pass_llrlllllrrrlrllrlllrrrlrlrllrlrllrlrlrllrlrllrrrrrrrl pass_llrlllllrrrlrllrlllrrrlrlrllrlrllrlrlrllrlrllrrrrrrrr

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrllrlrlrllrlrllrrrrrr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.l.r.l.r.l.r.l.l.r.l.r.l.l.r.r.r.r.r.r.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.l.r.l.r.l.r.l.l.r.l.r.l.l.r.r.r.r.r.r pass_llrlllllrrrlrllrlllrrrlrlrllrlrllrlrlrllrlrllrrrrrrl pass_llrlllllrrrlrllrlllrrrlrlrllrlrllrlrlrllrlrllrrrrrrr

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrllrlrlrllrlrllrrrrr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.l.r.l.r.l.r.l.l.r.l.r.l.l.r.r.r.r.r.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.l.r.l.r.l.r.l.l.r.l.r.l.l.r.r.r.r.r pass_llrlllllrrrlrllrlllrrrlrlrllrlrllrlrlrllrlrllrrrrrl pass_llrlllllrrrlrllrlllrrrlrlrllrlrllrlrlrllrlrllrrrrrr

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrllrlrlrllrlrllrrrr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.l.r.l.r.l.r.l.l.r.l.r.l.l.r.r.r.r.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.l.r.l.r.l.r.l.l.r.l.r.l.l.r.r.r.r pass_llrlllllrrrlrllrlllrrrlrlrllrlrllrlrlrllrlrllrrrrl pass_llrlllllrrrlrllrlllrrrlrlrllrlrllrlrlrllrlrllrrrrr

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrllrlrlrllrlrllrrr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.l.r.l.r.l.r.l.l.r.l.r.l.l.r.r.r.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.l.r.l.r.l.r.l.l.r.l.r.l.l.r.r.r pass_llrlllllrrrlrllrlllrrrlrlrllrlrllrlrlrllrlrllrrrl pass_llrlllllrrrlrllrlllrrrlrlrllrlrllrlrlrllrlrllrrrr

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrllrlrlrllrlrllrr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.l.r.l.r.l.r.l.l.r.l.r.l.l.r.r.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.l.r.l.r.l.r.l.l.r.l.r.l.l.r.r pass_llrlllllrrrlrllrlllrrrlrlrllrlrllrlrlrllrlrllrrl pass_llrlllllrrrlrllrlllrrrlrlrllrlrllrlrlrllrlrllrrr

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrllrlrlrllrlrllr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.l.r.l.r.l.r.l.l.r.l.r.l.l.r.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.l.r.l.r.l.r.l.l.r.l.r.l.l.r pass_llrlllllrrrlrllrlllrrrlrlrllrlrllrlrlrllrlrllrl pass_llrlllllrrrlrllrlllrrrlrlrllrlrllrlrlrllrlrllrr

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrllrlrlrllrlrll : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.l.r.l.r.l.r.l.l.r.l.r.l.l.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.l.r.l.r.l.r.l.l.r.l.r.l.l pass_llrlllllrrrlrllrlllrrrlrlrllrlrllrlrlrllrlrlll pass_llrlllllrrrlrllrlllrrrlrlrllrlrllrlrlrllrlrllr

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrllrlrlrllrlrlrll : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.l.r.l.r.l.r.l.l.r.l.r.l.r.l.l.ok := by
  apply Task.checked _ 0x7339c3b0ec70d6cda1d8763a0f346749d98ba43969cb46ccd98d99b306e33663666c369b471b386ce36700
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrllrlrlrllrlrlrlr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.l.r.l.r.l.r.l.l.r.l.r.l.r.l.r.ok := by
  apply Task.checked _ 0x1b3363670d9b1c6b63835b1c7274e3a436ad46b4d68d69ad03672c6b46d8d9ab039672e472cd86d5a8d59ab506ccd9b40d9b1d876386ad98ec3b1c1d3a3a4e961ad35a3667273390d66cc6b361acd98d66cc072cd8d63566ad46cb365c81d8b93b16358d69a9ccd35a1b36364d9b1ce03666b635b00d66b4e8ec7831b33672c6cd81ad663b4d81af1e1e3c18d72e4e5c8d435b31d6980d99cc6cce46e33718dc66e306ccdb61c3666d8e0dd3a19b1b356a36748d86ccd8db1b1b00
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrllrlrlrllrlrlrl : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.l.r.l.r.l.r.l.l.r.l.r.l.r.l.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.l.r.l.r.l.r.l.l.r.l.r.l.r.l pass_llrlllllrrrlrllrlllrrrlrlrllrlrllrlrlrllrlrlrll pass_llrlllllrrrlrllrlllrrrlrlrllrlrllrlrlrllrlrlrlr

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrllrlrlrllrlrlrrl : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.l.r.l.r.l.r.l.l.r.l.r.l.r.r.l.ok := by
  apply Task.checked _ 0x1cb39639672c39b3560d9a6d835a6c735a1ad83972762e472cd86ad4d69a8d5a9b3363641b335a6b41ad36366ac6ce5835ce035a69ab365b239672e41d9b06b5a6b60ec1b33671c9ae38e4738e4ec5c83ad360d6ce58d68760397272e46ccd98d99b306db0cdc637619b30db1ad353969a86c735a386d8d9ab0d8e6c700
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrllrlrlrllrlrlrrrl : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.l.r.l.r.l.r.l.l.r.l.r.l.r.r.r.l.ok := by
  apply Task.checked _ 0x1b3366366730db1c6e31b6337183671cdb0e1b339b61c1ba74336366b4d686b4d68d69ad06c374e866c6cd69ad0d69ad1ad3a0d80
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrllrlrlrllrlrlrrrrl : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.l.r.l.r.l.r.l.l.r.l.r.l.r.r.r.r.l.ok := by
  apply Task.checked _ 0x1ad35b0e9ad83ad87a0cd6cc6b661d98ecc18ec74762798e8ec474b3472e4e5a3666cc6ccd8359b31acd86b3670d66c039d1e87a266b635b0eb1d60c72cd8d35a6a6ccd8d91b38e4e71c80f47a1e899d63ac3ad1d6831d98e8e93a9748d399c6cc6ce3661b336366c366c6cd81ad35b0e743a6b61ce806aeb1d61d68f0635a66ce36371c35b1c6b4e0e719e880
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrllrlrlrllrlrlrrrrrll : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.l.r.l.r.l.r.l.l.r.l.r.l.r.r.r.r.r.l.l.ok := by
  apply Task.checked _ 0x6cd963668db0e6c6e0da69b86b60e5c9cb91a6d5a8d7486d34e9b41ad336c6c35b80d6c6b661ad3b06b4ecc3a76035a6b46cce4d99c86ccd98d99b30d66cc6b366035b1c727638ec4762ce961ad35a3969cb436669b346ccd8d99b00
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrllrlrlrllrlrlrrrrrlrl : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.l.r.l.r.l.r.l.l.r.l.r.l.r.r.r.r.r.l.r.l.ok := by
  apply Task.checked _ 0x6cd8dc366c366c760d69ac735b06b61cce6c3b03666cd8761d8e86b5b1ad83b0ecd8740d69ad1cb4e5a1b339366723719b31b8cd980
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrllrlrlrllrlrlrrrrrlrr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.l.r.l.r.l.r.l.l.r.l.r.l.r.r.r.r.r.l.r.r.ok := by
  apply Task.checked _ 0x72d3968d99cc6ccd8359b31b361acd9c366c0db43566ad46cb39721b835a6a6ccd8d91b38e4e7186d86b4d6c3703666cc6ccd986b363670d9b1b381acd6c39ad0eb47a06d5a8d69ad1d3a06ce364d9c71c8e71c9d8e390db1ab535a6a06ccd8d9c35b1b1ad3839c787a236ad46b4e8d69d03672c6cd1b6366ac03c5e266e931cb3963366ad46b41ab663599ad8d06ae95396699ad35366c6c8d835a9ab66c603969cb46cce6366721b33663666cc359b8e1acd980
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrllrlrlrllrlrlrrrrrlr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.l.r.l.r.l.r.l.l.r.l.r.l.r.r.r.r.r.l.r.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.l.r.l.r.l.r.l.l.r.l.r.l.r.r.r.r.r.l.r pass_llrlllllrrrlrllrlllrrrlrlrllrlrllrlrlrllrlrlrrrrrlrl pass_llrlllllrrrlrllrlllrrrlrlrllrlrllrlrlrllrlrlrrrrrlrr

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrllrlrlrllrlrlrrrrrl : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.l.r.l.r.l.r.l.l.r.l.r.l.r.r.r.r.r.l.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.l.r.l.r.l.r.l.l.r.l.r.l.r.r.r.r.r.l pass_llrlllllrrrlrllrlllrrrlrlrllrlrllrlrlrllrlrlrrrrrll pass_llrlllllrrrlrllrlllrrrlrlrllrlrllrlrlrllrlrlrrrrrlr

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrllrlrlrllrlrlrrrrrr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.l.r.l.r.l.r.l.l.r.l.r.l.r.r.r.r.r.r.ok := by
  apply Task.checked _ 0x1cdab50e36d18e6d871b8c366b4d686b4d4d9a6b41b1b6366c361b356a3566ad436366c6c0d9d319b1b4d68d86ccd8e71b0763c3c4cd8d9cb1ac73683666c6cd39b00d9ad35a1ad35a397272e40d99b1b3361ce38d9c3671b06cd8e35b1c399b8761ad8e06d8d69a9ad35a036c71b31b38d986b4d6c363670d9b1b1b381b36366c35b1d835b1ad86b63b01b35a6b435a6b46b935c81b2e4d71c723972762e436c6ad4d69a80
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrllrlrlrllrlrlrrrrr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.l.r.l.r.l.r.l.l.r.l.r.l.r.r.r.r.r.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.l.r.l.r.l.r.l.l.r.l.r.l.r.r.r.r.r pass_llrlllllrrrlrllrlllrrrlrlrllrlrllrlrlrllrlrlrrrrrl pass_llrlllllrrrlrllrlllrrrlrlrllrlrllrlrlrllrlrlrrrrrr

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrllrlrlrllrlrlrrrr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.l.r.l.r.l.r.l.l.r.l.r.l.r.r.r.r.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.l.r.l.r.l.r.l.l.r.l.r.l.r.r.r.r pass_llrlllllrrrlrllrlllrrrlrlrllrlrllrlrlrllrlrlrrrrl pass_llrlllllrrrlrllrlllrrrlrlrllrlrllrlrlrllrlrlrrrrr

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrllrlrlrllrlrlrrr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.l.r.l.r.l.r.l.l.r.l.r.l.r.r.r.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.l.r.l.r.l.r.l.l.r.l.r.l.r.r.r pass_llrlllllrrrlrllrlllrrrlrlrllrlrllrlrlrllrlrlrrrl pass_llrlllllrrrlrllrlllrrrlrlrllrlrllrlrlrllrlrlrrrr

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrllrlrlrllrlrlrr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.l.r.l.r.l.r.l.l.r.l.r.l.r.r.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.l.r.l.r.l.r.l.l.r.l.r.l.r.r pass_llrlllllrrrlrllrlllrrrlrlrllrlrllrlrlrllrlrlrrl pass_llrlllllrrrlrllrlllrrrlrlrllrlrllrlrlrllrlrlrrr

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrllrlrlrllrlrlr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.l.r.l.r.l.r.l.l.r.l.r.l.r.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.l.r.l.r.l.r.l.l.r.l.r.l.r pass_llrlllllrrrlrllrlllrrrlrlrllrlrllrlrlrllrlrlrl pass_llrlllllrrrlrllrlllrrrlrlrllrlrllrlrlrllrlrlrr

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrllrlrlrllrlrl : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.l.r.l.r.l.r.l.l.r.l.r.l.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.l.r.l.r.l.r.l.l.r.l.r.l pass_llrlllllrrrlrllrlllrrrlrlrllrlrllrlrlrllrlrll pass_llrlllllrrrlrllrlllrrrlrlrllrlrllrlrlrllrlrlr

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrllrlrlrllrlrrlll : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.l.r.l.r.l.r.l.l.r.l.r.r.l.l.l.ok := by
  apply Task.checked _ 0x1d8e398e71b0ed1c7386e38dc0d69b1b4d6c1ad86b9b0ec1ad3366ac6ce583cd835b4da1d80d9ad35a1cce4e6723719b31b8cd980
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrllrlrlrllrlrrllrl : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.l.r.l.r.l.r.l.l.r.l.r.r.l.l.r.l.ok := by
  apply Task.checked _ 0x6ad4d69ad0d99b31b33661cd9ad35a0e36d8639b56a1c6db0c0
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrllrlrlrllrlrrllrrll : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.l.r.l.r.l.r.l.l.r.l.r.r.l.l.r.r.l.l.ok := by
  apply Task.checked _ 0x6b4e59cb0db3560d9b60e6c6da1ad83672c6cd1cd5a9b363641cce6d06d34e6cd83b80d699ab365c8e59cb90766c1ad6c6b43b06ccd9c726b638e472cd0eb4d83b39634750397272e473398e67306dab0e3718db61c6cc366b4d46b4d4d69d06c6d8d6c386d58d9a36366c700f1c727638e474b3a586b4d68e669cb43666c6ccd86ce3670d9c700d6e1e1d8e1adb0ec3b11d98ba4ecc5872d3968e6731cce60db1c6cc6ccd86d36363670e66c6b806cd363566ad46cb93671c80
  decide +kernel
