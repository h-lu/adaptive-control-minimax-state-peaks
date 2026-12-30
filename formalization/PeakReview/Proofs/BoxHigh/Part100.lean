module

public import PeakReview.Proofs.BoxHigh.Part099

/-! Appendix B, high tree. Each hexadecimal instruction word describes one subtree
in preorder, low bit first. Its leaves are checked by reduction. This file covers
7366 leaves, numbered 775219 through 782584 from left to right. -/

@[expose] public section

namespace StatePeaks.Proof.FastBox.Direct.HighProof

set_option maxHeartbeats 12000000
set_option maxRecDepth 16384

theorem pass_llllrrrrrrllrlrrrrrllllllrrlrrlllrlrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l.l.l.r.r.l.r.r.l.l.l.r.l.r.l.l.ok := by
  apply Task.checked _ 0x1e3535c723787636435a72cd0d69cb3470d9672c7336364d6d1c721d686b5a23761e635b07a376701b2cd9635b1b26b638e41b2cd963b1b26ce38e435ad06b5b0d9b1c371e1b51b588ee3878e36b07335a7360d69cd86c0e59a6d4b365839669b62cd961b40e55b5a334d960
  decide +kernel

theorem pass_llllrrrrrrllrlrrrrrllllllrrlrrlllrlrlrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l.l.l.r.r.l.r.r.l.l.l.r.l.r.l.r.l.ok := by
  apply Task.checked _ 0x6e4e53b1b31ae3690ea8d6b344d6b62e4ea51748e9da1d9c3671c1bce0f31ccd6d01b2ce58d9c71c9b68cd06cb396399c726b68cd0dad078e35ad0d6d18d9a7361d1b48d734e6c1cd39c368736370d69b3435a6cd1c0d56cb3960d669b4b3961c0
  decide +kernel

theorem pass_llllrrrrrrllrlrrrrrllllllrrlrrlllrlrlrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l.l.l.r.r.l.r.r.l.l.l.r.l.r.l.r.r.ok := by
  apply Task.checked _ 0x6b9bb06f40e6e86e1e3936668e9ac768d90371e1d8d70d71d23767076783c71b5a01d3b43ae1b3c38379c1e6399ab680e9669b38e3935b46680ee3878e3761e70e6706f30e9ad6c01ccde61e635cd39b01e8ddc78037474f363701cdf1c07335b435b4639b1ce1b46d48f34dc1b8f0da86e3c35a6cd835a6cd86c00
  decide +kernel

theorem pass_llllrrrrrrllrlrrrrrllllllrrlrrlllrlrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l.l.l.r.r.l.r.r.l.l.l.r.l.r.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l.l.l.r.r.l.r.r.l.l.l.r.l.r.l.r pass_llllrrrrrrllrlrrrrrllllllrrlrrlllrlrlrl pass_llllrrrrrrllrlrrrrrllllllrrlrrlllrlrlrr

theorem pass_llllrrrrrrllrlrrrrrllllllrrlrrlllrlrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l.l.l.r.r.l.r.r.l.l.l.r.l.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l.l.l.r.r.l.r.r.l.l.l.r.l.r.l pass_llllrrrrrrllrlrrrrrllllllrrlrrlllrlrll pass_llllrrrrrrllrlrrrrrllllllrrlrrlllrlrlr

theorem pass_llllrrrrrrllrlrrrrrllllllrrlrrlllrlrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l.l.l.r.r.l.r.r.l.l.l.r.l.r.r.ok := by
  apply Task.checked _ 0x6f8c3cc6bc6c737803c6ee3c03c71b36367341b3639cc36b41b8e639bc0d56ce58359a6ce58706b9b1cde039b1bc1b34d9ac0e7a1b878e4d99a3a6b1d8d9078d359a371d8d90d69acd00e66cd8e6c1cd8e6c35ad073639e83669b3583669b361b41e71b8371e1b34d9b0371c74cf1c8de1d8d906cf1c8de1d350d69cb3406d68cd3658d9a6cd86c6d26b4e59a38e40
  decide +kernel

theorem pass_llllrrrrrrllrlrrrrrllllllrrlrrlllrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l.l.l.r.r.l.r.r.l.l.l.r.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l.l.l.r.r.l.r.r.l.l.l.r.l.r pass_llllrrrrrrllrlrrrrrllllllrrlrrlllrlrl pass_llllrrrrrrllrlrrrrrllllllrrlrrlllrlrr

theorem pass_llllrrrrrrllrlrrrrrllllllrrlrrlllrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l.l.l.r.r.l.r.r.l.l.l.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l.l.l.r.r.l.r.r.l.l.l.r.l pass_llllrrrrrrllrlrrrrrllllllrrlrrlllrll pass_llllrrrrrrllrlrrrrrllllllrrlrrlllrlr

theorem pass_llllrrrrrrllrlrrrrrllllllrrlrrlllrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l.l.l.r.r.l.r.r.l.l.l.r.r.ok := by
  apply Task.checked _ 0x798e66e8e9e6c6e039be38035cddc780e6f301cde60de83b8f06e3c3a678e46f0ec6c81e38dd879c399b06f30e9ad9b00dd8798d9b07a376701b8b3658d6c6c9b3638e40798e67a3a760e6f38035cddc780e6f301cde60de83b386ce3878e36b0db11e6399b60d6d39b06d370d80039e7a1b81dc78371c74f3d0dc0ee3c1b8e3a766e0771e0dc71acd681be383c9ae6c73800df1874d78de60e7000
  decide +kernel

theorem pass_llllrrrrrrllrlrrrrrllllllrrlrrlllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l.l.l.r.r.l.r.r.l.l.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l.l.l.r.r.l.r.r.l.l.l.r pass_llllrrrrrrllrlrrrrrllllllrrlrrlllrl pass_llllrrrrrrllrlrrrrrllllllrrlrrlllrr

theorem pass_llllrrrrrrllrlrrrrrllllllrrlrrlll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l.l.l.r.r.l.r.r.l.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l.l.l.r.r.l.r.r.l.l.l pass_llllrrrrrrllrlrrrrrllllllrrlrrllll pass_llllrrrrrrllrlrrrrrllllllrrlrrlllr

theorem pass_llllrrrrrrllrlrrrrrllllllrrlrrllrlll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l.l.l.r.r.l.r.r.l.l.r.l.l.l.ok := by
  apply Task.checked _ 0x1bcc3a769b80e6f8e0399b46d26d398e391da6e0d9b870dc71ad686ad68c0d6d86d89b370d8d91d9e0d9c6c399ab686b368e06b4d9672c0ee3c1b8e356b41e38d9a6cd8366c7361b50798e673639b035cd8e6e073637835a6cd601ad68cd36963669cd86d1b526b4d9a8e3906ad68e3936a58e6c7361b51b589ad366c36364356b40
  decide +kernel

theorem pass_llllrrrrrrllrlrrrrrllllllrrlrrllrllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l.l.l.r.r.l.r.r.l.l.r.l.l.r.ok := by
  apply Task.checked _ 0x1e63670d6b61ad8c375c1e70f19b40e59ac6b633936960d9672c6b8e3936961b50d9e1b46d26b4e68e391ccd69cd0da7361c39b1b86b5a1ad68c1ad3966b06b4d9672c360
  decide +kernel

theorem pass_llllrrrrrrllrlrrrrrllllllrrlrrllrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l.l.l.r.r.l.r.r.l.l.r.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l.l.l.r.r.l.r.r.l.l.r.l.l pass_llllrrrrrrllrlrrrrrllllllrrlrrllrlll pass_llllrrrrrrllrlrrrrrllllllrrlrrllrllr

theorem pass_llllrrrrrrllrlrrrrrllllllrrlrrllrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l.l.l.r.r.l.r.r.l.l.r.l.r.ok := by
  apply Task.checked _ 0x1dc78371c74d6c3ad86b8e0de70798e66d80399bb8e0f31ccd69cd80f46f38dc01bcc3a6b69ce039bb8e03c71b51b49b4e6c363646b69ce0da6e1b0dc786ad686ad68e00f31af46ecf01cde601b9bcc1bc0e7a1b87c70e66b368399b3639b073639b0dac0e9ae6c6e079c6e0dc786b4d9b000
  decide +kernel

theorem pass_llllrrrrrrllrlrrrrrllllllrrlrrllrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l.l.l.r.r.l.r.r.l.l.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l.l.l.r.r.l.r.r.l.l.r.l pass_llllrrrrrrllrlrrrrrllllllrrlrrllrll pass_llllrrrrrrllrlrrrrrllllllrrlrrllrlr

theorem pass_llllrrrrrrllrlrrrrrllllllrrlrrllrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l.l.l.r.r.l.r.r.l.l.r.r.ok := by
  apply Task.checked _ 0x737c7037a0f379837073d0dc3ce1cce1ccdb435b461d3ad83ccf06cf0da01b8e3a6b9a7381e71b8371e1ad36681bb8e0f31ccd9b1cd803799b81dc70f1c6b4d9a06f30e9ae6c7380734dc3636935a6cd1c723c71ad36686b4e68e1cd8e6c36b435ad1807c70e66f383cc6b69cd03d1bb8f00367a39e71b80e6f8e01cddc7039bb035cd8e70736370d6b41b8f0d9a6cd83669b361b41dc70f1c6cd366c0e66ce68f1b07398e6c35a6cd000
  decide +kernel

theorem pass_llllrrrrrrllrlrrrrrllllllrrlrrllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l.l.l.r.r.l.r.r.l.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l.l.l.r.r.l.r.r.l.l.r pass_llllrrrrrrllrlrrrrrllllllrrlrrllrl pass_llllrrrrrrllrlrrrrrllllllrrlrrllrr

theorem pass_llllrrrrrrllrlrrrrrllllllrrlrrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l.l.l.r.r.l.r.r.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l.l.l.r.r.l.r.r.l.l pass_llllrrrrrrllrlrrrrrllllllrrlrrlll pass_llllrrrrrrllrlrrrrrllllllrrlrrllr

theorem pass_llllrrrrrrllrlrrrrrllllllrrlrrlrlll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l.l.l.r.r.l.r.r.l.r.l.l.l.ok := by
  apply Task.checked _ 0x1ab572cd45c9d28
  decide +kernel

theorem pass_llllrrrrrrllrlrrrrrllllllrrlrrlrllrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l.l.l.r.r.l.r.r.l.r.l.l.r.l.ok := by
  apply Task.checked _ 0x74f34dc0ee3c1b8e35a6cd037c70798d73639b00e69ce1b46d26b4d9a38e46e38d69b3435a6cd1c366c7361ad686b5a30399b86d1b49ad3668e3647335a7360d69cd86c39b1ce1ad686ad68e06b4e59cb03c66cd8e7306cd8e6c35ad078d8e6ec0d56cd960d9a6cd58741ae6c6e0e71b86cd369b0371e1d353c72378770d9074cf1c8de1d8d60d69cb3501ad68b4d3669b3561b46d26b39668e3906b5a33936963669b361b46d49ad3966b0d8d90eb40
  decide +kernel

theorem pass_llllrrrrrrllrlrrrrrllllllrrlrrlrllrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l.l.l.r.r.l.r.r.l.r.l.l.r.r.ok := by
  apply Task.checked _ 0x6b6730da6c70d9e1d46d688f8e1e335b41ccd9a7360e69cd86d0355b5a334e943966a6b68cd36961d437345a69cd8dc36cd0d5b346356cd85d4871e548
  decide +kernel

theorem pass_llllrrrrrrllrlrrrrrllllllrrlrrlrllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l.l.l.r.r.l.r.r.l.r.l.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l.l.l.r.r.l.r.r.l.r.l.l.r pass_llllrrrrrrllrlrrrrrllllllrrlrrlrllrl pass_llllrrrrrrllrlrrrrrllllllrrlrrlrllrr

theorem pass_llllrrrrrrllrlrrrrrllllllrrlrrlrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l.l.l.r.r.l.r.r.l.r.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l.l.l.r.r.l.r.r.l.r.l.l pass_llllrrrrrrllrlrrrrrllllllrrlrrlrlll pass_llllrrrrrrllrlrrrrrllllllrrlrrlrllr

theorem pass_llllrrrrrrllrlrrrrrllllllrrlrrlrlrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l.l.l.r.r.l.r.r.l.r.l.r.l.ok := by
  apply Task.checked _ 0x72cd3d86b709ae2ea438f52a4f2a53e38733573606b5cd839a73875074f363703b8f06e38d9a6ce6806d9a2d34e6c7386d686ad9a31ab66c2ea41b34e6c38da4db345a39c786b4d9a1ad3668e1b3636730dad0d6b460f2a1cd370e8ecd13a96399b34f1b06cda39bc0eb341cd8e6f03b343578e4e5a183d4a8d5aad9cb0ce93aa510
  decide +kernel

theorem pass_llllrrrrrrllrlrrrrrllllllrrlrrlrlrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l.l.l.r.r.l.r.r.l.r.l.r.r.l.ok := by
  apply Task.checked _ 0x79e878371e1e635cd39b03cd8dc1ce370d5b340ddc781f1c399b3639b003c71bce3c0ee3878e356cd0379874d73639e801be383cc73366d1cde00f46f3d0f00dc786ad9b06cd367343a86cd3c6c3a8ecd11af1b1cdd80e6c73d06b34d9b2c0e6f06e1b9394ec6b87a369076364d5c8de1dc3710dcb3400
  decide +kernel

theorem pass_llllrrrrrrllrlrrrrrllllllrrlrrlrlrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l.l.l.r.r.l.r.r.l.r.l.r.r.r.ok := by
  apply Task.checked _ 0x733761d35d07379c03d1badc0737981ae8dcd13b163b3c1b8e36b41e3373435736180e6ec1b878e4e53cc733cc1ae8d6c41d70e71d4399c748e9ae69ce0799b8371e1d980d5ae6c2ea4e940
  decide +kernel

theorem pass_llllrrrrrrllrlrrrrrllllllrrlrrlrlrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l.l.l.r.r.l.r.r.l.r.l.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l.l.l.r.r.l.r.r.l.r.l.r.r pass_llllrrrrrrllrlrrrrrllllllrrlrrlrlrrl pass_llllrrrrrrllrlrrrrrllllllrrlrrlrlrrr

theorem pass_llllrrrrrrllrlrrrrrllllllrrlrrlrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l.l.l.r.r.l.r.r.l.r.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l.l.l.r.r.l.r.r.l.r.l.r pass_llllrrrrrrllrlrrrrrllllllrrlrrlrlrl pass_llllrrrrrrllrlrrrrrllllllrrlrrlrlrr

theorem pass_llllrrrrrrllrlrrrrrllllllrrlrrlrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l.l.l.r.r.l.r.r.l.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l.l.l.r.r.l.r.r.l.r.l pass_llllrrrrrrllrlrrrrrllllllrrlrrlrll pass_llllrrrrrrllrlrrrrrllllllrrlrrlrlr

theorem pass_llllrrrrrrllrlrrrrrllllllrrlrrlrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l.l.l.r.r.l.r.r.l.r.r.l.ok := by
  apply Task.checked _ 0x1e38e9a9e391bc3b1b303a678e46f0ec6b06b4e59ac0ddc1e635b07a376701b8cd3658d6d1b49b3638e41b334da58ed1b49b38e390d5ad035e8dda0e6f301cdd839e835c726cb1d8d9399b1b2073798370ece1ce387335b435b461d35ad83cd370733c3680f31ccd86b5b435b1c1d3ad83b3c1b8e36a072cd635b1c726d4b00d69cb35871b275a2c6ccd36963b1b2738e390d5ad0d66b470e59ac6b68cd36961d46d620
  decide +kernel
