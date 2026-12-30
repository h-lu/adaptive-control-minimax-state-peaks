module

public import PeakReview.Proofs.BoxSmall.Part042

/-! Appendix B, small tree. Each hexadecimal instruction word describes one subtree
in preorder, low bit first. Its leaves are checked by reduction. This file covers
7717 leaves, numbered 333113 through 340829 from left to right. -/

@[expose] public section

namespace StatePeaks.Proof.FastBox.Direct.SmallProof

set_option maxHeartbeats 12000000
set_option maxRecDepth 16384

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrllllrrlrrlllrr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.l.r.l.l.l.l.r.r.l.r.r.l.l.l.r.r.ok := by
  apply Task.checked _ 0x1b363cb9361b56a6ad41d8ed81b58db360db607636cd8d9b0e6c73603a766c0d9b3678c1b6d00db1cce4e6723719e31b8cf180d9b8f0f13d871e21ce5a72d1cce6399b00e5c9cb91ccdb0ec35b1e0d99b361dc1d8e81b6399c9cce46e33c63667301b8e59cb0e6b4d4e66c6c80
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrllllrrlrrlllr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.l.r.l.l.l.l.r.r.l.r.r.l.l.l.r.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.l.r.l.l.l.l.r.r.l.r.r.l.l.l.r pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrllllrrlrrlllrl pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrllllrrlrrlllrr

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrllllrrlrrlll : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.l.r.l.l.l.l.r.r.l.r.r.l.l.l.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.l.r.l.l.l.l.r.r.l.r.r.l.l.l pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrllllrrlrrllll pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrllllrrlrrlllr

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrllllrrlrrllr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.l.r.l.l.l.l.r.r.l.r.r.l.l.r.ok := by
  apply Task.checked _ 0x7378b3960f60ecd6870de59cb078766c383acc74749d2e90
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrllllrrlrrll : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.l.r.l.l.l.l.r.r.l.r.r.l.l.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.l.r.l.l.l.l.r.r.l.r.r.l.l pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrllllrrlrrlll pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrllllrrlrrllr

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrllllrrlrrlr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.l.r.l.l.l.l.r.r.l.r.r.l.r.ok := by
  apply Task.checked _ 0x1cd639cce6e1ce1e3c035f0cc6cdc9b91e8b0369cd9e2c1b4d6ccc0f47a1e88f1d878f066e9d0c738d9c39c6ce0d69b4da1ad366d0766c3b360366b4d686ce636730ecc76601d8ec3b1d83374e8639c6c738e61b8dc39c7381ad3666c35a6b60eb5875b01b35a6b436731b3987663b3006b4e71cf072e7079b0eb60ed1da06b4d68d9b1b3983b387670758eb00d69b3c371b839e1b8dc0eb61e87a3d035a6b46ce6399cc1d9c3b383ac75801d68eb43ad1d680
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrllllrrlrrl : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.l.r.l.l.l.l.r.r.l.r.r.l.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.l.r.l.l.l.l.r.r.l.r.r.l pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrllllrrlrrll pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrllllrrlrrlr

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrllllrrlrrrllllllll : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.l.r.l.l.l.l.r.r.l.r.r.r.l.l.l.l.l.l.l.l.ok := by
  apply Task.checked _ 0x1d3a3d0f463359b31acd986b366c359b36078f08d9a6c6ccd8d9c3671b1ae3835a71ce1d38e903599b358d9b0d9ad1ce0d1ab9672e472ce580f4599d9b0eb60eb61d6831ad3366c761ad8e1b3398ec3b1c1d3a3a4e9d181aeb47a1e8f418d78b93b1723580
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrllllrrlrrrlllllllr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.l.r.l.l.l.l.r.r.l.r.r.r.l.l.l.l.l.l.l.r.ok := by
  apply Task.checked _ 0x1ccd8e66c39c6c738d83666c6b61b363c1b3398d6d835b1d80ec72d3968e6731cce603672e478b93c58735a6a72d35a03671b27338d91d8e3c4ec71d21ce5a72d1cce6399b01ad35a39ab35603c71b8738dc1d3b0dc3a71b81ad8f360d6c760d6c7661d3b01ad35a35a6b43666e31b33661b38db1c3671b38072e4e5c8e9674b0d9ab51ccd8e66c3671ce1b38d80738e39c371c78e0e9d1d274b0d5a9ad35a1b3366366730d9c6ce1ace700d9b1b1b356365c9b8e3900
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrllllrrlrrrlllllll : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.l.r.l.l.l.l.r.r.l.r.r.r.l.l.l.l.l.l.l.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.l.r.l.l.l.l.r.r.l.r.r.r.l.l.l.l.l.l.l pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrllllrrlrrrllllllll pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrllllrrlrrrlllllllr

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrllllrrlrrrllllllr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.l.r.l.l.l.l.r.r.l.r.r.r.l.l.l.l.l.l.r.ok := by
  apply Task.checked _ 0x1ae5c9cb1b343b30eb4d13b36358751d988e9674b0
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrllllrrlrrrllllll : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.l.r.l.l.l.l.r.r.l.r.r.r.l.l.l.l.l.l.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.l.r.l.l.l.l.r.r.l.r.r.r.l.l.l.l.l.l pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrllllrrlrrrlllllll pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrllllrrlrrrllllllr

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrllllrrlrrrlllllr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.l.r.l.l.l.l.r.r.l.r.r.r.l.l.l.l.l.r.ok := by
  apply Task.checked _ 0x1ad3666e3c371e0e7873c0f45835a6ba71d2738c60d69ae71ce1e3c1874d78b303d14d69cce6399cc367386ce703ad1d6875a3ad036c74e8ec7601ad399cc6ce61acd9c359b381d68f0f4781b63a74763b006b4d9ce1b36706ce70d9b36075a3d09ad35a35a6b43ac758435a6b3670d9ae0d9ad8735b03d14d69ad1ad35a1d8ec2075a3ad08
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrllllrrlrrrlllll : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.l.r.l.l.l.l.r.r.l.r.r.r.l.l.l.l.l.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.l.r.l.l.l.l.r.r.l.r.r.r.l.l.l.l.l pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrllllrrlrrrllllll pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrllllrrlrrrlllllr

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrllllrrlrrrllllrlllll : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.l.r.l.l.l.l.r.r.l.r.r.r.l.l.l.l.r.l.l.l.l.l.ok := by
  apply Task.checked _ 0x75a8f43d1e833d2e93361d66c1d66c3ad818eb31749d98b1ac6cd58d8d8e6c6c3699b1b360d966cb91a7361b4d8e6d06b63398d6c0d6c6b661d3b074d6cc3a7600
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrllllrrlrrrllllrllllrl : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.l.r.l.l.l.l.r.r.l.r.r.r.l.l.l.l.r.l.l.l.l.r.l.ok := by
  apply Task.checked _ 0x6b3366c71d8e1ad8ec3b1c1ce3343cb3635835cb396347660d66b63b0e93a74748d1d69b07a59b18e83a7467a30d69ad1cb939686b4d68d9ac6cd81b1ab3563566cb90d86ad4d69a8e99e30d8d69ad1b06ccd98d99cc3666cc6ccd983ac75875a3c0db1ba740d96a7338d91b38e4ec71c87366b4d40d66c6cd86b36359c1e3c3c46d8dd3a06ce58d9cb0e6d5806cce639672e466d58d835b1ad336c60d69cb34cd699ad31b06b4d5ad300
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrllllrrlrrrllllrllllrr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.l.r.l.l.l.l.r.r.l.r.r.r.l.l.l.l.r.l.l.l.l.r.r.ok := by
  apply Task.checked _ 0x7575a3ad0eb47a0c3af1e1e260ebd1e851d6a0cf4e8e9d0cd87a7474e866c1ec7615a3d8ec2b418
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrllllrrlrrrllllrllllr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.l.r.l.l.l.l.r.r.l.r.r.r.l.l.l.l.r.l.l.l.l.r.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.l.r.l.l.l.l.r.r.l.r.r.r.l.l.l.l.r.l.l.l.l.r pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrllllrrlrrrllllrllllrl pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrllllrrlrrrllllrllllrr

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrllllrrlrrrllllrllll : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.l.r.l.l.l.l.r.r.l.r.r.r.l.l.l.l.r.l.l.l.l.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.l.r.l.l.l.l.r.r.l.r.r.r.l.l.l.l.r.l.l.l.l pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrllllrrlrrrllllrlllll pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrllllrrlrrrllllrllllr

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrllllrrlrrrllllrlllrl : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.l.r.l.l.l.l.r.r.l.r.r.r.l.l.l.l.r.l.l.l.r.l.ok := by
  apply Task.checked _ 0x1ad356cd30e9ad983a6b5e261d3a834d66cc6b3661acd99b0d66ccd81d68eb08ecd87476275a68e8e91d2cd86e33663666cc369ad1c6ce1cd38d9c0d9b1b361ad8d6c1ad8d9b0d6c7600
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrllllrrlrrrllllrlllrr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.l.r.l.l.l.l.r.r.l.r.r.r.l.l.l.l.r.l.l.l.r.r.ok := by
  apply Task.checked _ 0x1ad3a761ce1d3a3d066b935a366cc6cd60ec5e20d69b34cd69a9b363b06c0d69e8cf44cd66cc6cd61d70eb061ad357363c3ac78303d1e84d66cc6b3661acdd3a19b0d66e9d0cd81d68eb423669b1ab53669a8d9726ce3906b69b41ab5b1b360ec1ad34d99b1b26ce38d9c1d38e4e71c83ad8d6835cb3963966876606b598ecc3a4e9d47486db0cdc637466e30db1ad3535a6b41b1cd6c386d8d59ab0d8e6c7037499b1b4d8d86ccd8e66c1b336366c6c6e0d9b1b33600
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrllllrrlrrrllllrlllr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.l.r.l.l.l.l.r.r.l.r.r.r.l.l.l.l.r.l.l.l.r.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.l.r.l.l.l.l.r.r.l.r.r.r.l.l.l.l.r.l.l.l.r pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrllllrrlrrrllllrlllrl pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrllllrrlrrrllllrlllrr

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrllllrrlrrrllllrlll : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.l.r.l.l.l.l.r.r.l.r.r.r.l.l.l.l.r.l.l.l.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.l.r.l.l.l.l.r.r.l.r.r.r.l.l.l.l.r.l.l.l pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrllllrrlrrrllllrllll pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrllllrrlrrrllllrlllr

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrllllrrlrrrllllrllrll : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.l.r.l.l.l.l.r.r.l.r.r.r.l.l.l.l.r.l.l.r.l.l.ok := by
  apply Task.checked _ 0x6e38e71c3c71ce3c0d99b31b358dc6ce3939c7206b33663666d366c06cd98d99b3639c738738c0d6cc6ad9b1ac035a6b472d35a1b336c63666d8c3671b5a6b46b4e8386ce36ce91c03726e46dad0ec3b61c36cd9a1d879a21b356a3719cc78ce61b66ac38db1c36d1c6ce00
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrllllrrlrrrllllrllrlr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.l.r.l.l.l.l.r.r.l.r.r.r.l.l.l.l.r.l.l.r.l.r.ok := by
  apply Task.checked _ 0x72e70e5e2366c7726c36cd8d9cc366c6ce7006b366372cd86cd9cc6cd86ce70d9b006cd8f31b39b1b370738e6e00d9b31b58dc6cdc39b0e6e1ce00356b46b4e5a1b336d870d99b6c30d9c6d69ad1ad35a0e1b38dad35a35a6b41c0399d8db64e5c83760ec6d9672e41bb03b1e5ce1cbc701bce073738e4f1c720f5a01cd8dc678c6e33986d5a9ad35a0e3cd870dab535a6a1c6d68e00
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrllllrrlrrrllllrllrl : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.l.r.l.l.l.l.r.r.l.r.r.r.l.l.l.l.r.l.l.r.l.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.l.r.l.l.l.l.r.r.l.r.r.r.l.l.l.l.r.l.l.r.l pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrllllrrlrrrllllrllrll pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrllllrrlrrrllllrllrlr

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrllllrrlrrrllllrllrr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.l.r.l.l.l.l.r.r.l.r.r.r.l.l.l.l.r.l.l.r.r.ok := by
  apply Task.checked _ 0x6e4e5c8dd8ec3c7606dd3a06e5b272e7036d5a81b3b1d8763c0dba740db2e4e71c86dab501bc787c0dd3a3a740f2e70e5c86d69ad1b34d680d9e3c3c473a7474e81b9c7272e439ad3535a6b400db1cb93972399cc733980d9dc3b839c3b47a1b83cc766c1cec1d636cd83780735a6b47339399c80d973361b38e71b0738f1788db0e6cd86db035a69b61b636c0e71a73a586cd68e6acd5a81ad3398d99cd6806d8e5c9cb91cce6399cc0736366e1e1ad8e1b36c3c3b1c0e6b4d68e672733900
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrllllrrlrrrllllrllr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.l.r.l.l.l.l.r.r.l.r.r.r.l.l.l.l.r.l.l.r.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.l.r.l.l.l.l.r.r.l.r.r.r.l.l.l.l.r.l.l.r pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrllllrrlrrrllllrllrl pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrllllrrlrrrllllrllrr

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrllllrrlrrrllllrll : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.l.r.l.l.l.l.r.r.l.r.r.r.l.l.l.l.r.l.l.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.l.r.l.l.l.l.r.r.l.r.r.r.l.l.l.l.r.l.l pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrllllrrlrrrllllrlll pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrllllrrlrrrllllrllr

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrllllrrlrrrllllrlr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.l.r.l.l.l.l.r.r.l.r.r.r.l.l.l.l.r.l.r.ok := by
  apply Task.checked _ 0x75a3673a3d836c7a0dc7b06d8f00e797272c0e6ce3b31c75274e3a41d6b40ec6cdc786cf073c39c06ecd81ce71d2e93960ed80d74e8cf44c75a68758e86b58eb4c3a740
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrllllrrlrrrllllrl : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.l.r.l.l.l.l.r.r.l.r.r.r.l.l.l.l.r.l.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.l.r.l.l.l.l.r.r.l.r.r.r.l.l.l.l.r.l pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrllllrrlrrrllllrll pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrllllrrlrrrllllrlr

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrllllrrlrrrllllrr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.l.r.l.l.l.l.r.r.l.r.r.r.l.l.l.l.r.r.ok := by
  apply Task.checked _ 0x1ad369b38ec768763c035a6b39c73c1b9c1e8f43d1e80369b3678f086b4d9bc3e0f140f47a135a6cd8d9cc366c6ce703ad1d6875a3ad036c74e8ec7601ad36731cce61b39c367381d68eb43ad1d681b63a74763b006b4e71b37078e6e0768eb426b4d68e9ad0eb1d610d69b39c36738366e1b3703ad1d684d69ad1ad35a1d63ac2075a3ad08
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrllllrrlrrrllllr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.l.r.l.l.l.l.r.r.l.r.r.r.l.l.l.l.r.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.l.r.l.l.l.l.r.r.l.r.r.r.l.l.l.l.r pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrllllrrlrrrllllrl pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrllllrrlrrrllllrr

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrllllrrlrrrllll : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.l.r.l.l.l.l.r.r.l.r.r.r.l.l.l.l.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.l.r.l.l.l.l.r.r.l.r.r.r.l.l.l.l pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrllllrrlrrrlllll pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrllllrrlrrrllllr
