module

public import PeakReview.Proofs.BoxSmall.Part024

/-! Appendix B, small tree. Each hexadecimal instruction word describes one subtree
in preorder, low bit first. Its leaves are checked by reduction. This file covers
7746 leaves, numbered 192302 through 200047 from left to right. -/

@[expose] public section

namespace StatePeaks.Proof.FastBox.Direct.SmallProof

set_option maxHeartbeats 12000000
set_option maxRecDepth 16384

theorem pass_llrlllllrrrlrllrlllrrllrlrrlrlrrlllrrrrrr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.l.l.r.l.r.r.l.r.l.r.r.l.l.l.r.r.r.r.r.r.ok := by
  apply Task.checked _ 0x1cb39635a3566ad46acd9720d6cd83666b635b0760d9a6c6cd364d99b1b235c71c9ad8e3906b5b1ad06ad9cb1cb3960ecc0d72e4e5c8e59cb07661d69b0e86bb172762c6b0ecc3ad310dc66cc6e33661cd9ad35a0e36d870e6cd5871b6306d5a8d5a9ad350d8da6d1c36c6b61b1b3835a6a7334d686cd8d9366c7381b86b635b0dc1ab356366c370d9b1b803b1749d8b1b346ccd399a3666cc6ccd83671b1b38e1b3635b0d6c700
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrllrlrrlrlrrlllrrrrr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.l.l.r.l.r.r.l.r.l.r.r.l.l.l.r.r.r.r.r.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.l.l.r.l.r.r.l.r.l.r.r.l.l.l.r.r.r.r.r pass_llrlllllrrrlrllrlllrrllrlrrlrlrrlllrrrrrl pass_llrlllllrrrlrllrlllrrllrlrrlrlrrlllrrrrrr

theorem pass_llrlllllrrrlrllrlllrrllrlrrlrlrrlllrrrr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.l.l.r.l.r.r.l.r.l.r.r.l.l.l.r.r.r.r.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.l.l.r.l.r.r.l.r.l.r.r.l.l.l.r.r.r.r pass_llrlllllrrrlrllrlllrrllrlrrlrlrrlllrrrrl pass_llrlllllrrrlrllrlllrrllrlrrlrlrrlllrrrrr

theorem pass_llrlllllrrrlrllrlllrrllrlrrlrlrrlllrrr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.l.l.r.l.r.r.l.r.l.r.r.l.l.l.r.r.r.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.l.l.r.l.r.r.l.r.l.r.r.l.l.l.r.r.r pass_llrlllllrrrlrllrlllrrllrlrrlrlrrlllrrrl pass_llrlllllrrrlrllrlllrrllrlrrlrlrrlllrrrr

theorem pass_llrlllllrrrlrllrlllrrllrlrrlrlrrlllrr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.l.l.r.l.r.r.l.r.l.r.r.l.l.l.r.r.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.l.l.r.l.r.r.l.r.l.r.r.l.l.l.r.r pass_llrlllllrrrlrllrlllrrllrlrrlrlrrlllrrl pass_llrlllllrrrlrllrlllrrllrlrrlrlrrlllrrr

theorem pass_llrlllllrrrlrllrlllrrllrlrrlrlrrlllr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.l.l.r.l.r.r.l.r.l.r.r.l.l.l.r.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.l.l.r.l.r.r.l.r.l.r.r.l.l.l.r pass_llrlllllrrrlrllrlllrrllrlrrlrlrrlllrl pass_llrlllllrrrlrllrlllrrllrlrrlrlrrlllrr

theorem pass_llrlllllrrrlrllrlllrrllrlrrlrlrrlll : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.l.l.r.l.r.r.l.r.l.r.r.l.l.l.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.l.l.r.l.r.r.l.r.l.r.r.l.l.l pass_llrlllllrrrlrllrlllrrllrlrrlrlrrllll pass_llrlllllrrrlrllrlllrrllrlrrlrlrrlllr

theorem pass_llrlllllrrrlrllrlllrrllrlrrlrlrrllrl : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.l.l.r.l.r.r.l.r.l.r.r.l.l.r.l.ok := by
  apply Task.checked _ 0x1b3963668db1ab3560d99cd8369a6d368760e59cb1ad1ab5356a365a9b38e41ada6d06ccd6c6b60ec0d99ab3658e59cb0766c1da6c3a1ab972738e46b0ecc3ad31d0397272e46e33663719b30736c38dc636d19b30d9ad351ab3a61b1b4da386d8d8d8d9c03b172762c74b346b4d4d99a6cd0d99b1b26ce3635c700
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrllrlrrlrlrrllrrl : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.l.l.r.l.r.r.l.r.l.r.r.l.l.r.r.l.ok := by
  apply Task.checked _ 0x6cd8e6c3b0d6c70d666b4d68761ae70e835b3687476275b1ac3a3b310e5a72d1b339366721b8cd98d99cc39ad871b3873638d980
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrllrlrrlrlrrllrrrl : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.l.l.r.l.r.r.l.r.l.r.r.l.l.r.r.r.l.ok := by
  apply Task.checked _ 0x6cce4d99c8dc66e31b8cd9839b35a6b41c6db0c736ad438db6186cd69ad0d69ad1ae4d720d8dab51ad353969ad06c366b4d686b4d68d69ad06c6d8d59ab0d80
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrllrlrrlrlrrllrrrrl : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.l.l.r.l.r.r.l.r.l.r.r.l.l.r.r.r.r.l.ok := by
  apply Task.checked _ 0x1ad9b0ec3b1c35b4d8761d88e9749d2c3667273346e33663666cc1b33663666c366c6cd86b4d700d69b1ab365b2365c9b38e40e9674b1ac72d353666c6ce0d671b26b4e39c06b5b1ad80eb631d1d989d663a3a46b1d8ce3670e671b3836699b1b36361b336366c0d69b361ad35b06b4d6c3a7601ad336671b26cd8e39c1d8e393b1c7206cd33671b1b38e1b3635b0d6c7074e39c39d1835cb39636680
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrllrlrrlrlrrllrrrrrl : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.l.l.r.l.r.r.l.r.l.r.r.l.l.r.r.r.r.r.l.ok := by
  apply Task.checked _ 0x1ad35a370d9b0e71b86b60d9cb1ad1d366ac1cce706cce6d0ec0d666b635b0761ad9b0ec1b3366cb1b3960f360ed368740d69ad1cb939721b3398d99cc36d871b8c6da3366039c72762e472ce961ab535a6a3969a9b3363640d6c71d8e1ad8ec3b11d8ba4ec586b4d68e5c9cb436669b3346e33663666c06b4d8d9ab1b36580
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrllrlrrlrlrrllrrrrrr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.l.l.r.l.r.r.l.r.l.r.r.l.l.r.r.r.r.r.r.ok := by
  apply Task.checked _ 0x6e33663666c366c71b386ce360e71b1ad86cd8e1b3639b435b0d6c76036ac6b4d68e5a72d03659cb91cb3961cd9ab50399c6c9b38e391d8e393b1c721b635a6a72d35a06b4d639ad80
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrllrlrrlrlrrllrrrrr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.l.l.r.l.r.r.l.r.l.r.r.l.l.r.r.r.r.r.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.l.l.r.l.r.r.l.r.l.r.r.l.l.r.r.r.r.r pass_llrlllllrrrlrllrlllrrllrlrrlrlrrllrrrrrl pass_llrlllllrrrlrllrlllrrllrlrrlrlrrllrrrrrr

theorem pass_llrlllllrrrlrllrlllrrllrlrrlrlrrllrrrr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.l.l.r.l.r.r.l.r.l.r.r.l.l.r.r.r.r.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.l.l.r.l.r.r.l.r.l.r.r.l.l.r.r.r.r pass_llrlllllrrrlrllrlllrrllrlrrlrlrrllrrrrl pass_llrlllllrrrlrllrlllrrllrlrrlrlrrllrrrrr

theorem pass_llrlllllrrrlrllrlllrrllrlrrlrlrrllrrr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.l.l.r.l.r.r.l.r.l.r.r.l.l.r.r.r.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.l.l.r.l.r.r.l.r.l.r.r.l.l.r.r.r pass_llrlllllrrrlrllrlllrrllrlrrlrlrrllrrrl pass_llrlllllrrrlrllrlllrrllrlrrlrlrrllrrrr

theorem pass_llrlllllrrrlrllrlllrrllrlrrlrlrrllrr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.l.l.r.l.r.r.l.r.l.r.r.l.l.r.r.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.l.l.r.l.r.r.l.r.l.r.r.l.l.r.r pass_llrlllllrrrlrllrlllrrllrlrrlrlrrllrrl pass_llrlllllrrrlrllrlllrrllrlrrlrlrrllrrr

theorem pass_llrlllllrrrlrllrlllrrllrlrrlrlrrllr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.l.l.r.l.r.r.l.r.l.r.r.l.l.r.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.l.l.r.l.r.r.l.r.l.r.r.l.l.r pass_llrlllllrrrlrllrlllrrllrlrrlrlrrllrl pass_llrlllllrrrlrllrlllrrllrlrrlrlrrllrr

theorem pass_llrlllllrrrlrllrlllrrllrlrrlrlrrll : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.l.l.r.l.r.r.l.r.l.r.r.l.l.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.l.l.r.l.r.r.l.r.l.r.r.l.l pass_llrlllllrrrlrllrlllrrllrlrrlrlrrlll pass_llrlllllrrrlrllrlllrrllrlrrlrlrrllr

theorem pass_llrlllllrrrlrllrlllrrllrlrrlrlrrlrll : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.l.l.r.l.r.r.l.r.l.r.r.l.r.l.l.ok := by
  apply Task.checked _ 0x73566ad438db1c36b61c6ce0d9ccd8d939c71b21b6c1b5b0f06d3672c3760db1e0371c726b8e391d8b93b161b35a6a35a6a72d35a06b4d8db1ad81b39635a35ab1ab3560d6cd81ad8e3c4ee1c748e9674b0e5a72d1cce6399b06ccd8d99b0e71c6ce1b38e035a69b35639672c0d9a6c6ad4d9a6c8d9726ce3906b69b40356a6b4d686cce63667236d866e31b6c337180e71b1b38738f0dc706b638ec4ecd8747621b35a6b43969cb46ccd98d99b00
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrllrlrrlrlrrlrlrl : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.l.l.r.l.r.r.l.r.l.r.r.l.r.l.r.l.ok := by
  apply Task.checked _ 0x78e39c3c71ce0ec71ce1d8e39c0d9cb1ad1d366ac1cce706cce6c3b072ce58d68d59ab51ab365c835b4da0d99ad8d6c1d80d9ad35a1cb939723719b31b8cd980
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrllrlrrlrlrrlrlrrl : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.l.l.r.l.r.r.l.r.l.r.r.l.r.l.r.r.l.ok := by
  apply Task.checked _ 0x6b4d4d69ad0d99b31b33661cdab50e374636d5871b8c0
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrllrlrrlrlrrlrlrrrlll : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.l.l.r.l.r.r.l.r.l.r.r.l.r.l.r.r.r.l.l.l.ok := by
  apply Task.checked _ 0x6d35a36b60d6c366d8760d6c6b1b63566cb06b6c1b3366d0ec0d5ad8d6c1d8766c3a1ae59cb1cb360ecc3b4d10e5a72d1cce6399cc1b8cd98dc66cc36c6acd5871cd8e1b4da38d9c03c5c9d8b1b346b4d4e5a6b43666c6c9b33636700
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrllrlrrlrlrrlrlrrrllrl : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.l.l.r.l.r.r.l.r.l.r.r.l.r.l.r.r.r.l.l.r.l.ok := by
  apply Task.checked _ 0x6cdc3c35b1c367368761ad8e0f3874762769b0e8e90d69ad1cb939721b33663666c39b471b31b38d980
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrllrlrrlrlrrlrlrrrllrrl : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.l.l.r.l.r.r.l.r.l.r.r.l.r.l.r.r.r.l.l.r.r.l.ok := by
  apply Task.checked _ 0x1cb93968d99cc6cce60db619b8c6e337186d8d69ad1cb4d683639b35a6a1c36c6ad4d69ad071cd6c380
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrllrlrrlrlrrlrlrrrllrrrl : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.l.l.r.l.r.r.l.r.l.r.r.l.r.l.r.r.r.l.l.r.r.r.l.ok := by
  apply Task.checked _ 0x7638e4ec71d23a59d2c35a6b47334e5a1b3363666c3671b31b38e035a69b3563672c0d9b1b1ab356a365c9b38e41ada6d03ce1d1d27662e91d2cd86e33663666c39b471b386ce367039b1b1ad86cd8e1b4d8db435b0d9b1d806ccd966cb91cb9397206b4d3666c6c9b38e36706b638e4ec71c835ad8d680
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrllrlrrlrlrrlrlrrrllrrrr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.l.l.r.l.r.r.l.r.l.r.r.l.r.l.r.r.r.l.l.r.r.r.r.ok := by
  apply Task.checked _ 0x1b5396c8d9c71b386cd8e35b1c0db35a6b40d9b3961b6c0d9b2c72ce5c86d9ab506cd8db40e5b272dc706cdc3b0ec70d6cd8761d8e06d58e5a72d1b3398d99cc0738e59b0e6acd5a81b2e4e71c8f1674b0db1cb4d4d99b1b340da6c735b00
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrllrlrrlrlrrlrlrrrllrrr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.l.l.r.l.r.r.l.r.l.r.r.l.r.l.r.r.r.l.l.r.r.r.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.l.l.r.l.r.r.l.r.l.r.r.l.r.l.r.r.r.l.l.r.r.r pass_llrlllllrrrlrllrlllrrllrlrrlrlrrlrlrrrllrrrl pass_llrlllllrrrlrllrlllrrllrlrrlrlrrlrlrrrllrrrr

theorem pass_llrlllllrrrlrllrlllrrllrlrrlrlrrlrlrrrllrr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.l.l.r.l.r.r.l.r.l.r.r.l.r.l.r.r.r.l.l.r.r.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.l.l.r.l.r.r.l.r.l.r.r.l.r.l.r.r.r.l.l.r.r pass_llrlllllrrrlrllrlllrrllrlrrlrlrrlrlrrrllrrl pass_llrlllllrrrlrllrlllrrllrlrrlrlrrlrlrrrllrrr

theorem pass_llrlllllrrrlrllrlllrrllrlrrlrlrrlrlrrrllr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.l.l.r.l.r.r.l.r.l.r.r.l.r.l.r.r.r.l.l.r.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.l.l.r.l.r.r.l.r.l.r.r.l.r.l.r.r.r.l.l.r pass_llrlllllrrrlrllrlllrrllrlrrlrlrrlrlrrrllrl pass_llrlllllrrrlrllrlllrrllrlrrlrlrrlrlrrrllrr

theorem pass_llrlllllrrrlrllrlllrrllrlrrlrlrrlrlrrrll : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.l.l.r.l.r.r.l.r.l.r.r.l.r.l.r.r.r.l.l.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.l.l.r.l.r.r.l.r.l.r.r.l.r.l.r.r.r.l.l pass_llrlllllrrrlrllrlllrrllrlrrlrlrrlrlrrrlll pass_llrlllllrrrlrllrlllrrllrlrrlrlrrlrlrrrllr

theorem pass_llrlllllrrrlrllrlllrrllrlrrlrlrrlrlrrrlr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.l.l.r.l.r.r.l.r.l.r.r.l.r.l.r.r.r.l.r.ok := by
  apply Task.checked _ 0x6d9ab0e36c70dad1c6ce0db1ab53666c6c86e1b35a386d8d9cb0dc371c0d59b2e472ce5c86db06cd8dc1ad35a36d0d9b06ce3935b1c723972762c36ad46b4d4e5a6a0d69b1b4d683672c6b46d58d9ab06b9c0366b4d686b4d68d99c9b33903666c6ce1b38d8d71c1ad8e39c35b1c7621b56a35a6b472d39680dc71b386ce361b368d8d9c366c781cd36c3b0d6c70d99b4da1d8763a06cd69ad0d69ad1b339399c81cb397239672c36ac6acd5a80
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrllrlrrlrlrrlrlrrrl : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.l.l.r.l.r.r.l.r.l.r.r.l.r.l.r.r.r.l.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.l.l.r.l.r.r.l.r.l.r.r.l.r.l.r.r.r.l pass_llrlllllrrrlrllrlllrrllrlrrlrlrrlrlrrrll pass_llrlllllrrrlrllrlllrrllrlrrlrlrrlrlrrrlr

theorem pass_llrlllllrrrlrllrlllrrllrlrrlrlrrlrlrrrr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.l.l.r.l.r.r.l.r.l.r.r.l.r.l.r.r.r.r.ok := by
  apply Task.checked _ 0x1b56a6ae5a0e3cd870dad35a3969cb41c766c3837338e66c39c71ce3606db0766e43c1ce6731ccd87638e70e71ce036d836cb39721b80
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrllrlrrlrlrrlrlrrr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.l.l.r.l.r.r.l.r.l.r.r.l.r.l.r.r.r.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.l.l.r.l.r.r.l.r.l.r.r.l.r.l.r.r.r pass_llrlllllrrrlrllrlllrrllrlrrlrlrrlrlrrrl pass_llrlllllrrrlrllrlllrrllrlrrlrlrrlrlrrrr

theorem pass_llrlllllrrrlrllrlllrrllrlrrlrlrrlrlrr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.l.l.r.l.r.r.l.r.l.r.r.l.r.l.r.r.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.l.l.r.l.r.r.l.r.l.r.r.l.r.l.r.r pass_llrlllllrrrlrllrlllrrllrlrrlrlrrlrlrrl pass_llrlllllrrrlrllrlllrrllrlrrlrlrrlrlrrr

theorem pass_llrlllllrrrlrllrlllrrllrlrrlrlrrlrlr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.l.l.r.l.r.r.l.r.l.r.r.l.r.l.r.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.l.l.r.l.r.r.l.r.l.r.r.l.r.l.r pass_llrlllllrrrlrllrlllrrllrlrrlrlrrlrlrl pass_llrlllllrrrlrllrlllrrllrlrrlrlrrlrlrr

theorem pass_llrlllllrrrlrllrlllrrllrlrrlrlrrlrl : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.l.l.r.l.r.r.l.r.l.r.r.l.r.l.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.l.l.r.l.r.r.l.r.l.r.r.l.r.l pass_llrlllllrrrlrllrlllrrllrlrrlrlrrlrll pass_llrlllllrrrlrllrlllrrllrlrrlrlrrlrlr

theorem pass_llrlllllrrrlrllrlllrrllrlrrlrlrrlrrl : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.l.l.r.l.r.r.l.r.l.r.r.l.r.r.l.ok := by
  apply Task.checked _ 0x1cce6399cc36d871b8c6d8cd98366ac6cd961b1ce361b4da36366c1ab365c8e59cb90e6d5a8366d1ba0d6c6b46db06cd80e6b4d68e5a72d0356a73363646ce38e4d6c71c87366b4d680
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrllrlrrlrlrrlrrr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.l.l.r.l.r.r.l.r.l.r.r.l.r.r.r.ok := by
  apply Task.checked _ 0x1cce6399cc36d5a871d8c6dab0e3c60d5a9ad35a1cb4e5a3666cc6ccd81b86cd58d59ab50d86ad4d69a8d69a9b33636436369ad1b0733939723719b31b8ce60e6d1c6cc6e38d986cd8d9b0d8e71c366c6c6ce039b35a6b40d5a9ccd3646ce393671c721b6c0e5a6b46ccd8d99b06ce3636670d9b1b86b6381cdab506cd963672c36d803a6b4d68e5a72d03969cb47336399b06cd8e3670d9c6c35a6b46e1b361ce370d6c07366b4d680
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrllrlrrlrlrrlrr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.l.l.r.l.r.r.l.r.l.r.r.l.r.r.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.l.l.r.l.r.r.l.r.l.r.r.l.r.r pass_llrlllllrrrlrllrlllrrllrlrrlrlrrlrrl pass_llrlllllrrrlrllrlllrrllrlrrlrlrrlrrr

theorem pass_llrlllllrrrlrllrlllrrllrlrrlrlrrlr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.l.l.r.l.r.r.l.r.l.r.r.l.r.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.l.l.r.l.r.r.l.r.l.r.r.l.r pass_llrlllllrrrlrllrlllrrllrlrrlrlrrlrl pass_llrlllllrrrlrllrlllrrllrlrrlrlrrlrr

theorem pass_llrlllllrrrlrllrlllrrllrlrrlrlrrl : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.l.l.r.l.r.r.l.r.l.r.r.l.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.l.l.r.l.r.r.l.r.l.r.r.l pass_llrlllllrrrlrllrlllrrllrlrrlrlrrll pass_llrlllllrrrlrllrlllrrllrlrrlrlrrlr

theorem pass_llrlllllrrrlrllrlllrrllrlrrlrlrrrl : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.l.l.r.l.r.r.l.r.l.r.r.r.l.ok := by
  apply Task.checked _ 0x1b335e62e93b31636687661d69a27a59d2c6b43a3b311d98b3a960eb4d83d2cd8d61d0d7669b0e8ea4eb4d19d23a59b0759875a6c3a0
  decide +kernel
