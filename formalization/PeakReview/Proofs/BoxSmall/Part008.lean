module

public import PeakReview.Proofs.BoxSmall.Part007

/-! Appendix B, small tree. Each hexadecimal instruction word describes one subtree
in preorder, low bit first. Its leaves are checked by reduction. This file covers
7578 leaves, numbered 61397 through 68974 from left to right. -/

@[expose] public section

namespace StatePeaks.Proof.FastBox.Direct.SmallProof

set_option maxHeartbeats 12000000
set_option maxRecDepth 16384

theorem pass_llrlllllrrrllllrr : small.l.l.r.l.l.l.l.l.r.r.r.l.l.l.l.r.r.ok := by
  apply Task.checked _ 0x1d3a3b1d60cd8e67273391b33718d99b8c1d99b0d66ce9d1360f4e8e9d0cd87a7474e866c073a6b4793c80e9d1d63ac19b1cce4e6723666e31b33718359b3a744d86b39d3a26c1e9d1d3a19b0f4e8e9d0cd80e6b4d68f27900fa63b4c2b51ed31da7056a0eb475a1399cc73398763b0758eb08
  decide +kernel

theorem pass_llrlllllrrrllllr : small.l.l.r.l.l.l.l.l.r.r.r.l.l.l.l.r.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.l.l.l.r pass_llrlllllrrrllllrl pass_llrlllllrrrllllrr

theorem pass_llrlllllrrrllll : small.l.l.r.l.l.l.l.l.r.r.r.l.l.l.l.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.l.l.l pass_llrlllllrrrlllll pass_llrlllllrrrllllr

theorem pass_llrlllllrrrlllrll : small.l.l.r.l.l.l.l.l.r.r.r.l.l.l.r.l.l.ok := by
  apply Task.checked _ 0x6d59cb4d6838db4636d586788dab1cce4e5a36d8678c6e33981e1cd59cad4387395a9ccd350e36c70359a6ccd4d661ae9c721ba1b58e361b58e363661b4e38d98e666cc35a6a6b4d6872e46c6b5636b0d86b4cd8d9c0d6c761d386b4d9b0d69ad80dab51ad3535a6b40d659b38b1cb35b161cdab036659b38e391cb3474da1ccd80dab1ab3969cb40
  decide +kernel

theorem pass_llrlllllrrrlllrlr : small.l.l.r.l.l.l.l.l.r.r.r.l.l.l.r.l.r.ok := by
  apply Task.checked _ 0x1ad36731ae4763b03639cb4e5a399c9cce41c366b4d68e9d071b5672d35a0e0e9d1d3a19b1ab35a6b43666cc6cce61acdb1c359b8e036d06e9d0cd8dab51cce4e5c8d66cc6ce606e03ac758569b3358d668d99cce1acd9839c67a3c0d9ae90738ad359a6b358d871b07b3361d9875a3ad0674ba7430f663ac3ac7833980d5a9ad35a1ae4d68ecc7640
  decide +kernel

theorem pass_llrlllllrrrlllrl : small.l.l.r.l.l.l.l.l.r.r.r.l.l.l.r.l.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.l.l.r.l pass_llrlllllrrrlllrll pass_llrlllllrrrlllrlr

theorem pass_llrlllllrrrlllrrll : small.l.l.r.l.l.l.l.l.r.r.r.l.l.l.r.r.l.l.ok := by
  apply Task.checked _ 0x1b56a3969cb46cce4d9720
  decide +kernel

theorem pass_llrlllllrrrlllrrlrlll : small.l.l.r.l.l.l.l.l.r.r.r.l.l.l.r.r.l.r.l.l.l.ok := by
  apply Task.checked _ 0x1ad353969ad0e669b36360d8d6ac6d61c35ad351ad986c74e383667272e46b366359b30758eb0eb1d606c6b4d68d97272d0d669b31b33663666b03706b4d68d6c9ae43b1c758ec0d8d5a9cb4d686b4d66c6cc1b0399b1cce741ad8d6c1ad39674e8e7066ba63974e035a6f1336700d59ad35a1cb4d68d5b31ae40e719b31b33586acd69a8d66b3350d8da7470da6d1c6cc1ad8ec3b1c372c674d6b341b3741ccdd0d6c06d8d59cb4d680
  decide +kernel

theorem pass_llrlllllrrrlllrrlrllrl : small.l.l.r.l.l.l.l.l.r.r.r.l.l.l.r.r.l.r.l.l.r.l.ok := by
  apply Task.checked _ 0x1ad5a8d6cd0e39d1c36c75871ccc35a6b472e4e5c86ccd8d668e71c6cc6ccd981b86acd69ad0d9a6ccd359a0d86b4d4e5a72d0d99b1b3358d99ac0dc35ab51b35686c0e99cd6cd06b706cdd0d6c1d8e39c35b86b61ad8ec0d74e8e90d59ad35a1cb4d6366726cce40d738e471b635a6b4d603967638e9c1d1b56359a72d35a0796339ad68035ab51cb4d68d99c9cb40
  decide +kernel

theorem pass_llrlllllrrrlllrrlrllrrl : small.l.l.r.l.l.l.l.l.r.r.r.l.l.l.r.r.l.r.l.l.r.r.l.ok := by
  apply Task.checked _ 0x6b4d68e5c9cb43666c9b3391acd98d66cc0
  decide +kernel

theorem pass_llrlllllrrrlllrrlrllrrrl : small.l.l.r.l.l.l.l.l.r.r.r.l.l.l.r.r.l.r.l.l.r.r.r.l.ok := by
  apply Task.checked _ 0x78f0f1e0cdd2639674e3a7071ad5a8d9a6b4d680de3c19b3946e58cda6b366c035a6b635b0d6c760d69b361ad35b03c5e8f40d69ad1ad35a1d8e8eb1d01ad3a7474e1ad35b0e9d81c6b4d4d69ad0e9d1d3a00
  decide +kernel

theorem pass_llrlllllrrrlllrrlrllrrrr : small.l.l.r.l.l.l.l.l.r.r.r.l.l.l.r.r.l.r.l.l.r.r.r.r.ok := by
  apply Task.checked _ 0x1ad35a366726cce4366b1b361d98d66cc0db0d69a9cb4d686ccd3666c6b3606e0d69ad1cb939686ce366359ac6b3581b86acd69ad0d66ccd98360d66cc6ccd986b366359b307663b30eb47581b374e81b33939723719b31b8cd98399c6cc7338d986e9d0e3636c6d6870dd31c6c6d3a380e6b56a06ccd98d99b2359b31acd983b31d98758eb039b0e5a72d1b3366366721b3358d99ac3699b1ce386cce36606db00
  decide +kernel

theorem pass_llrlllllrrrlllrrlrllrrr : small.l.l.r.l.l.l.l.l.r.r.r.l.l.l.r.r.l.r.l.l.r.r.r.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.l.l.r.r.l.r.l.l.r.r.r pass_llrlllllrrrlllrrlrllrrrl pass_llrlllllrrrlllrrlrllrrrr

theorem pass_llrlllllrrrlllrrlrllrr : small.l.l.r.l.l.l.l.l.r.r.r.l.l.l.r.r.l.r.l.l.r.r.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.l.l.r.r.l.r.l.l.r.r pass_llrlllllrrrlllrrlrllrrl pass_llrlllllrrrlllrrlrllrrr

theorem pass_llrlllllrrrlllrrlrllr : small.l.l.r.l.l.l.l.l.r.r.r.l.l.l.r.r.l.r.l.l.r.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.l.l.r.r.l.r.l.l.r pass_llrlllllrrrlllrrlrllrl pass_llrlllllrrrlllrrlrllrr

theorem pass_llrlllllrrrlllrrlrll : small.l.l.r.l.l.l.l.l.r.r.r.l.l.l.r.r.l.r.l.l.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.l.l.r.r.l.r.l.l pass_llrlllllrrrlllrrlrlll pass_llrlllllrrrlllrrlrllr

theorem pass_llrlllllrrrlllrrlrlr : small.l.l.r.l.l.l.l.l.r.r.r.l.l.l.r.r.l.r.l.r.ok := by
  apply Task.checked _ 0x1d38e366399c6b0d59ad35a1ace67306c6d8e8e1ad5a36b43639c7035cc761ad8ec1ccd9b0d9ceb0399b361adc036ac72d35397272d03599ac7333663666b072e4d6c761d8e0735ab03666c6b31b63a38e663999b307638e4d6c761ad8e07355ad3506b4d669ac35cb90dc0
  decide +kernel

theorem pass_llrlllllrrrlllrrlrl : small.l.l.r.l.l.l.l.l.r.r.r.l.l.l.r.r.l.r.l.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.l.l.r.r.l.r.l pass_llrlllllrrrlllrrlrll pass_llrlllllrrrlllrrlrlr

theorem pass_llrlllllrrrlllrrlrr : small.l.l.r.l.l.l.l.l.r.r.r.l.l.l.r.r.l.r.r.ok := by
  apply Task.checked _ 0x7397272d1e339399c838dad353969cb41c39cb4d68e5c9cb41c6d9ad350c366b4d686dab50cf18db619e30dad35a35a6b41c6d9ad35a0e1b5a6a6b4d6838db35a6a1c076c1b6399c9cb91b6c33c636d19e30386d5a8db19cc78ce46d59ad35a0e36d58636b5a6a1c6e8c0f0e9cb93968f19c9cce41c0
  decide +kernel

theorem pass_llrlllllrrrlllrrlr : small.l.l.r.l.l.l.l.l.r.r.r.l.l.l.r.r.l.r.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.l.l.r.r.l.r pass_llrlllllrrrlllrrlrl pass_llrlllllrrrlllrrlrr

theorem pass_llrlllllrrrlllrrl : small.l.l.r.l.l.l.l.l.r.r.r.l.l.l.r.r.l.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.l.l.r.r.l pass_llrlllllrrrlllrrll pass_llrlllllrrrlllrrlr

theorem pass_llrlllllrrrlllrrrl : small.l.l.r.l.l.l.l.l.r.r.r.l.l.l.r.r.r.l.ok := by
  apply Task.checked _ 0x1ad35a397272e4359b31acd91d98ecc0
  decide +kernel

theorem pass_llrlllllrrrlllrrrrl : small.l.l.r.l.l.l.l.l.r.r.r.l.l.l.r.r.r.r.l.ok := by
  apply Task.checked _ 0x1ad35a6ce638d86cd8db19c1b3a6d1d3a1a6c35a733a6b4373836075b0d9ad83ad1d9b01ad3535a6b43a6b474f203d615a9ccd8e99c399c6cc359b1b35a6b0d8d86b3635ac66c0d69ad874ec1d6c3ad80d59ad351ad35a3a7403e9d166c3d3a3a743360eb475a0ce9d1d3a187d35a3a74394d875a71d3a19b075a3ad0674e8e9d0c0
  decide +kernel

theorem pass_llrlllllrrrlllrrrrr : small.l.l.r.l.l.l.l.l.r.r.r.l.l.l.r.r.r.r.r.ok := by
  apply Task.checked _ 0x6cec7613636c73398e6730d99d8c6ccec60760dd3a1e63cc3b1d606e1b4e67273391b33c63667303c0e9d1d3a19b1ad3535a6b4359b74e8386ce36e9d0706b374e8e9d070d66e9d1d3a0e036cd69ad01d3a3a74336356a6b4d686ce36d870d99b630d66e9d1d3a0e1acdd2e9d0701b5ad300
  decide +kernel

theorem pass_llrlllllrrrlllrrrr : small.l.l.r.l.l.l.l.l.r.r.r.l.l.l.r.r.r.r.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.l.l.r.r.r.r pass_llrlllllrrrlllrrrrl pass_llrlllllrrrlllrrrrr

theorem pass_llrlllllrrrlllrrr : small.l.l.r.l.l.l.l.l.r.r.r.l.l.l.r.r.r.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.l.l.r.r.r pass_llrlllllrrrlllrrrl pass_llrlllllrrrlllrrrr

theorem pass_llrlllllrrrlllrr : small.l.l.r.l.l.l.l.l.r.r.r.l.l.l.r.r.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.l.l.r.r pass_llrlllllrrrlllrrl pass_llrlllllrrrlllrrr

theorem pass_llrlllllrrrlllr : small.l.l.r.l.l.l.l.l.r.r.r.l.l.l.r.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.l.l.r pass_llrlllllrrrlllrl pass_llrlllllrrrlllrr

theorem pass_llrlllllrrrlll : small.l.l.r.l.l.l.l.l.r.r.r.l.l.l.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.l.l pass_llrlllllrrrllll pass_llrlllllrrrlllr

theorem pass_llrlllllrrrllr : small.l.l.r.l.l.l.l.l.r.r.r.l.l.r.ok := by
  apply Task.checked _ 0x6e3969cb473393c6720e39ab5a3969cb9070db1cb4e5a399c9cce41c735672e4e5a0e0da9d46dd35a0e36d5a8639b5a6b41c6dab5a0c3a71ea4e1ba744e36ad68c701b6d681b3c6731db0cf187638e63cc71ce03c1ab53968e6cd69ad071b6b4d6838736b4d6838e6d69ad0706ba744d8dad35a3c781c35d3a26c6e669ccd1d8ec0d80db5a6b40d9db0cf18f619e30ecd871d38766c38ec701bb500
  decide +kernel

theorem pass_llrlllllrrrll : small.l.l.r.l.l.l.l.l.r.r.r.l.l.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.l pass_llrlllllrrrlll pass_llrlllllrrrllr

theorem pass_llrlllllrrrlrllllll : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.l.l.l.l.ok := by
  apply Task.checked _ 0x1b335e8b31ad69a1d274eb30c68d99ad35835acc6d0f544
  decide +kernel

theorem pass_llrlllllrrrlrlllllrl : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.l.l.l.r.l.ok := by
  apply Task.checked _ 0x78ccd3cb31ae9c6e1d38d8738e701d8f2cd81d4d9b8e393437506cdd0e706ab569ab6874e853572cd350ea9c2359a6a6ec38e4e58e9668356ad9a8b34d46ad50
  decide +kernel

theorem pass_llrlllllrrrlrlllllrr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.l.l.l.r.r.ok := by
  apply Task.checked _ 0x6f0f0e7c1e0f45e88dcb4e71ce06dab5076c3d06d6c36d839c1bc71ce1e38e7039cb4e5a3c6731e33980ecd86d9b2d90366b61b3567338e41cdb40738ce9d18d68e5c9cb46cce63666c1b363670d670d6c6b61d380d69b1ad9639672c0d669ab3658e59a1ae60f4678c69cce3670d9c6c3699b1ccdc1ad8d6c0e9ad873a1d368f406b4cd966b62c72ce941b33659d2c68d6cc03966e331ad1ce36393c761b86e235b166b662c0d69b1ccdc38e4d99b3686b61d23cc59d98b06d335a6c0
  decide +kernel

theorem pass_llrlllllrrrlrlllllr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.l.l.l.r.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.l.l.l.r pass_llrlllllrrrlrlllllrl pass_llrlllllrrrlrlllllrr

theorem pass_llrlllllrrrlrlllll : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.l.l.l.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.l.l.l pass_llrlllllrrrlrllllll pass_llrlllllrrrlrlllllr

theorem pass_llrlllllrrrlrllllr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.l.l.r.ok := by
  apply Task.checked _ 0x6e8f436358
  decide +kernel

theorem pass_llrlllllrrrlrllll : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.l.l.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.l.l pass_llrlllllrrrlrlllll pass_llrlllllrrrlrllllr
