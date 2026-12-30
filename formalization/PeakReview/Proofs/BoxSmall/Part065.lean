module

public import PeakReview.Proofs.BoxSmall.Part064

/-! Appendix B, small tree. Each hexadecimal instruction word describes one subtree
in preorder, low bit first. Its leaves are checked by reduction. This file covers
7811 leaves, numbered 503312 through 511122 from left to right. -/

@[expose] public section

namespace StatePeaks.Proof.FastBox.Direct.SmallProof

set_option maxHeartbeats 12000000
set_option maxRecDepth 16384

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrrrrrrrr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.r.r.r.r.r.r.r.ok := by
  apply Task.checked _ 0x6b4d9ec3e0c78cd96ce1b2d9c1ce8e70eb61db006cf1e1d8ec18e66ce398d9b1b360e71ce1db0e6d801ad3678bc781ce3670e71ce0ed1d9b0768ed00d69b938f8f0366e1cce706cdc367381d6c3ad83ad1d6801d6a3b60eb475a06ce39ad35a3cc7981c3671cd69ad1e635cc0e0d69b35a6b43b1e61d63ac0dc1ad366b4d68798f30eb1d606e03d8eb0ad47ac76166b075a3ad00
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrrrrrrr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.r.r.r.r.r.r.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.r.r.r.r.r.r pass_llrlllllrrrlrllrlllrrrlrlrllrrrrrrrl pass_llrlllllrrrlrllrlllrrrlrlrllrrrrrrrr

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrrrrrr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.r.r.r.r.r.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.r.r.r.r.r pass_llrlllllrrrlrllrlllrrrlrlrllrrrrrrl pass_llrlllllrrrlrllrlllrrrlrlrllrrrrrrr

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrrrrr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.r.r.r.r.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.r.r.r.r pass_llrlllllrrrlrllrlllrrrlrlrllrrrrrl pass_llrlllllrrrlrllrlllrrrlrlrllrrrrrr

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrrrr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.r.r.r.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.r.r.r pass_llrlllllrrrlrllrlllrrrlrlrllrrrrl pass_llrlllllrrrlrllrlllrrrlrlrllrrrrr

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrrr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.r.r.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.r.r pass_llrlllllrrrlrllrlllrrrlrlrllrrrl pass_llrlllllrrrlrllrlllrrrlrlrllrrrr

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.r.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.r pass_llrlllllrrrlrllrlllrrrlrlrllrrl pass_llrlllllrrrlrllrlllrrrlrlrllrrr

theorem pass_llrlllllrrrlrllrlllrrrlrlrllr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r pass_llrlllllrrrlrllrlllrrrlrlrllrl pass_llrlllllrrrlrllrlllrrrlrlrllrr

theorem pass_llrlllllrrrlrllrlllrrrlrlrll : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l pass_llrlllllrrrlrllrlllrrrlrlrlll pass_llrlllllrrrlrllrlllrrrlrlrllr

theorem pass_llrlllllrrrlrllrlllrrrlrlrlr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.r.ok := by
  apply Task.checked _ 0x6b5a6b9c7273c3a76061ad35b3a7474e8306b4e67370d9b60ee1dc0d0d69ae9b61d3a1e8f4181e8a3a66b5e38e70743d8c379c7231e98399f0e37870f1c78e0e9d1d274b06b66c6b06bc5d278b1b343b303a59d3a3a40ed36e71c8c3a7a60e9ae7467a261d3a831ccf631d1e6275a68e8e91ad80f5e3c3c7830ebc78660eb51e831accd99e2f1c3972358799b06b9672c68eb06ae5c9b918ecd0ecd31d074e8cd07d47a1e898d7662e93a963503a747a1e8e0
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrrlrlrl : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l pass_llrlllllrrrlrllrlllrrrlrlrll pass_llrlllllrrrlrllrlllrrrlrlrlr

theorem pass_llrlllllrrrlrllrlllrrrlrlrr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.r.ok := by
  apply Task.checked _ 0x7a3d0aeb475a14
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrrlrlr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r pass_llrlllllrrrlrllrlllrrrlrlrl pass_llrlllllrrrlrllrlllrrrlrlrr

theorem pass_llrlllllrrrlrllrlllrrrlrl : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l pass_llrlllllrrrlrllrlllrrrlrll pass_llrlllllrrrlrllrlllrrrlrlr

theorem pass_llrlllllrrrlrllrlllrrrlrrllll : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.r.l.l.l.l.ok := by
  apply Task.checked _ 0x1ade8f063ba71c8c3cc7a60d7a3d0a6b5b1d874e86b635b5630d6c6b981f441af478535d3a3a70e9d874e0c0
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrrlrrlllrll : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.r.l.l.l.r.l.l.ok := by
  apply Task.checked _ 0x1ae98f30ec760d78f0ec4c6cd66cb91ad06b6635ad3037a23666e31b337186ce39b3a61c3671b6381acd9b0d66b60eb361d6c03b1d1d27670e8e91ba586cce6399a36d1c6cc6ccd83671ae1ae386d336366c366c700
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrrlrrlllrlrl : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.r.l.l.l.r.l.r.l.ok := by
  apply Task.checked _ 0x1ba63b0f31d83a66b34e66c6c8e5c9d8e3b1c06b5a6d81b3672c6b960f303a59ec63a3a740dc66cc6e33987366b4d6838db61c36b561c6d8c1d8cd8d9c399b1b38359b1b334d9a1ae71e06e1b363cb0dc1acd58e363671b00
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrrlrrlllrlrr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.r.l.l.l.r.l.r.r.ok := by
  apply Task.checked _ 0x1ad9b637070d6d9a3cb035b670c6eb1c0f8f06763b0eb1d60c6e71c8cd9b1b361b38d98d99b3074e8e9d0d69ad874d6c01ccec761d63b063a66cce6366731b3360e71c9d3b0e7003a747a1f30f40dc71b6c31b336d187336369ad35a35a6b41c3671cd59ad35a0e06b4dce19b0d69ccd83d38e9d0cd8797499b00
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrrlrrlllrlr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.r.l.l.l.r.l.r.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.r.l.l.l.r.l.r pass_llrlllllrrrlrllrlllrrrlrrlllrlrl pass_llrlllllrrrlrllrlllrrrlrrlllrlrr

theorem pass_llrlllllrrrlrllrlllrrrlrrlllrl : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.r.l.l.l.r.l.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.r.l.l.l.r.l pass_llrlllllrrrlrllrlllrrrlrrlllrll pass_llrlllllrrrlrllrlllrrrlrrlllrlr

theorem pass_llrlllllrrrlrllrlllrrrlrrlllrr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.r.l.l.l.r.r.ok := by
  apply Task.checked _ 0x1cb3cc761d8e838e5c9cb46ccd98d99cc1ace3670d71b386b35c0374e3919ad358e5c9cb439726b8d8d9c035d3a3a466b4d68d99cc73390e71c9acd70d9c074cd9a72d35a1ae71ce00
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrrlrrlllr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.r.l.l.l.r.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.r.l.l.l.r pass_llrlllllrrrlrllrlllrrrlrrlllrl pass_llrlllllrrrlrllrlllrrrlrrlllrr

theorem pass_llrlllllrrrlrllrlllrrrlrrlll : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.r.l.l.l.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.r.l.l.l pass_llrlllllrrrlrllrlllrrrlrrllll pass_llrlllllrrrlrllrlllrrrlrrlllr

theorem pass_llrlllllrrrlrllrlllrrrlrrllr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.r.l.l.r.ok := by
  apply Task.checked _ 0x74b4ee9c631e987a63a0c
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrrlrrll : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.r.l.l.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.r.l.l pass_llrlllllrrrlrllrlllrrrlrrlll pass_llrlllllrrrlrllrlllrrrlrrllr

theorem pass_llrlllllrrrlrllrlllrrrlrrlr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.r.l.r.ok := by
  apply Task.checked _ 0x1e8f43d1e833e8e743d87b033cc6b987663b307c21f17a3d066b98d68ecc7660f1e107ad1d685758eb0a3da3d0aeb1d61418
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrrlrrl : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.r.l.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.r.l pass_llrlllllrrrlrllrlllrrrlrrll pass_llrlllllrrrlrllrlllrrrlrrlr

theorem pass_llrlllllrrrlrllrlllrrrlrrrlll : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.r.r.l.l.l.ok := by
  apply Task.checked _ 0x6bd1e87a3d0635d38e4d6c761d8ec0e0d78f0f47a0c6b96763a3a7060d69ba7474e8335cc6b6c706b98d6d306ad4e5c9d3b0e9d066b4d68d69ad0e71d8ec0366b1ae9d1d383356a6b4d68733a7401e8f43d1e806bb1e853a66b98d730d6c798366b1e58cd59ad35a1b9c06b58e99b35a6a380f45e8f400
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrrlrrrllrllll : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.r.r.l.l.r.l.l.l.l.ok := by
  apply Task.checked _ 0x1b6c33718dc66cc39ad3535a6b41c6d9ad35a0e1cd5a9ad35a0e36b56a1c0d9acd8761b1d638d86d9a38d8e99b072d35a3666cc6ccd9839c738758d9ac0e6c359ac72e4e5a1cb935c71b381ba0d69ad1b3366366721ce339ac7381b86cd3969a8d738e43700
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrrlrrrllrlllr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.r.r.l.l.r.l.l.l.r.ok := by
  apply Task.checked _ 0x1ad6cd86e5c83763835b58e879835d38e7071ccd3668dd19cc6cce60d6c761d8e1d336d835b8366e86b601d8cd66c7336399a1ce3935b1d86b638079633669ac6cce6399cc1d38e9c35b86b61ad8ec0399acd96c8e59d8e3900e9d1d26b9674e8e9d063e97230ee9d1d231e980
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrrlrrrllrlll : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.r.r.l.l.r.l.l.l.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.r.r.l.l.r.l.l.l pass_llrlllllrrrlrllrlllrrrlrrrllrllll pass_llrlllllrrrlrllrlllrrrlrrrllrlllr

theorem pass_llrlllllrrrlrllrlllrrrlrrrllrllr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.r.r.l.l.r.l.l.r.ok := by
  apply Task.checked _ 0x6cda6c763b068e66cd3669b34396738e700d9b363b1ad831ad9b33586b9c7203c787a3d06763b0eb1d60c738e4ec761d8ec0e8d99cc6cce61b38db5a1c371c6ec381ad35b0d69ad835a73361ad366c01e2f47a0cf31d8758eb0635d8e8e9c19cce6399b0d9c6e386ce3660e9d874ec1ad35b0d69ad800e9d1d3a1d6f1e830ebe8f4180d9c6d6ad4386ce36d5870733636c6b4d68d69ad06c399b1b635a6b46b4d68381ad39c74e866c35a6b9c3360f4e8ec7583361e9d1d63a19b00
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrrlrrrllrll : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.r.r.l.l.r.l.l.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.r.r.l.l.r.l.l pass_llrlllllrrrlrllrlllrrrlrrrllrlll pass_llrlllllrrrlrllrlllrrrlrrrllrllr

theorem pass_llrlllllrrrlrllrlllrrrlrrrllrlrll : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.r.r.l.l.r.l.r.l.l.ok := by
  apply Task.checked _ 0x1b6ac38dc636d866e30db1ad35a397272d071cd5a9ad35a0e1d35a6b472d396838e6cd69ad070359b1cb4d686b9c7381b1b359ac372c361ad35a6b43738c3636cd1d1b06cce6366723666cc6ccd983ac6cd61d9c3b380e6e90e5a72d1b3366366721ace3670e671b386ce35c06db03667273391b33663666cc1cd8e70eb87581cd86b4d68d99c9b3390e71ce1b38d635c6c0db600
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrrlrrrllrlrlrl : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.r.r.l.l.r.l.r.l.r.l.ok := by
  apply Task.checked _ 0x1f2c63a3cc7435d3a3a7435e4c6b6cd186b98f630386ba5c9e98ec3cc741d06ba74749b63cc3b1d818d6bb1d1d3a0c0
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrrlrrrllrlrlrrl : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.r.r.l.l.r.l.r.l.r.r.l.ok := by
  apply Task.checked _ 0x1d38e70dce8761d8ec0dd3a3a43c6731cce61b5ab50e36d8636d5a1c6e8c1ccdc35b0d9b86b60e6726cd8d9c1f187374e81ae71cc3a36d81b3671ce0e39ba60dcb19b6c00d78e3a707472d35a3c6731e339835b1e1b8e1d8cdc366c399b86b600e59d8ec3b1d07a5873398e66c36d871b8c6ec3371835b1ad86b63b06e71c8ce6d83a66db03cb19cdb07337006e71c8cd69ad1cce6399cc1e38e70d9b86b61ad8d6c00
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrrlrrrllrlrlrrr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.r.r.l.l.r.l.r.l.r.r.r.ok := by
  apply Task.checked _ 0x1ccd9a6b4d6872cdc71e380d6b59b0dcb90366b35a6b0d738e701adad1d80
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrrlrrrllrlrlrr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.r.r.l.l.r.l.r.l.r.r.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.r.r.l.l.r.l.r.l.r.r pass_llrlllllrrrlrllrlllrrrlrrrllrlrlrrl pass_llrlllllrrrlrllrlllrrrlrrrllrlrlrrr

theorem pass_llrlllllrrrlrllrlllrrrlrrrllrlrlr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.r.r.l.l.r.l.r.l.r.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.r.r.l.l.r.l.r.l.r pass_llrlllllrrrlrllrlllrrrlrrrllrlrlrl pass_llrlllllrrrlrllrlllrrrlrrrllrlrlrr

theorem pass_llrlllllrrrlrllrlllrrrlrrrllrlrl : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.r.r.l.l.r.l.r.l.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.r.r.l.l.r.l.r.l pass_llrlllllrrrlrllrlllrrrlrrrllrlrll pass_llrlllllrrrlrllrlllrrrlrrrllrlrlr

theorem pass_llrlllllrrrlrllrlllrrrlrrrllrlrrl : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.r.r.l.l.r.l.r.r.l.ok := by
  apply Task.checked _ 0x1b38e6cd69ad070d9c6d9ad35a0e0d9b1ad5a8d69ad1e4f20d8733636ad46b4d68e9ad06c0f4e8e9d0cd879c74e866c1e9d15a3d3a2cd80
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrrlrrrllrlrrr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.r.r.l.l.r.l.r.r.r.ok := by
  apply Task.checked _ 0x7c7833a74763b063cb919ad35a399cc7339839c7386b4d6c35a6b600e674e8ec760c74cd66c7336399a1ce393a761d3b003d1e859d8ec2c763b0ec760d79c31adad1e7181ae63763a035e8f40d99b8c6ccdc61b38db35a6b41c3671b66b4d68381ad399b0d69b360f8f0ec760cd87c5d8f066c01e8f43b47a0cec758758eb063b1d1d386e63730db1d81f47a06ccf18d99cc369c6d9ad358386ce36b66c1c0d69ad86b4d6c1de3c19b0d9f1e0cd800f987b075e8f428ebd1e8580
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrrlrrrllrlrr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.r.r.l.l.r.l.r.r.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.r.r.l.l.r.l.r.r pass_llrlllllrrrlrllrlllrrrlrrrllrlrrl pass_llrlllllrrrlrllrlllrrrlrrrllrlrrr

theorem pass_llrlllllrrrlrllrlllrrrlrrrllrlr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.r.r.l.l.r.l.r.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.r.r.l.l.r.l.r pass_llrlllllrrrlrllrlllrrrlrrrllrlrl pass_llrlllllrrrlrllrlllrrrlrrrllrlrr

theorem pass_llrlllllrrrlrllrlllrrrlrrrllrl : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.r.r.l.l.r.l.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.r.r.l.l.r.l pass_llrlllllrrrlrllrlllrrrlrrrllrll pass_llrlllllrrrlrllrlllrrrlrrrllrlr
