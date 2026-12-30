module

public import PeakReview.Proofs.BoxSmall.Part046

/-! Appendix B, small tree. Each hexadecimal instruction word describes one subtree
in preorder, low bit first. Its leaves are checked by reduction. This file covers
7741 leaves, numbered 364331 through 372071 from left to right. -/

@[expose] public section

namespace StatePeaks.Proof.FastBox.Direct.SmallProof

set_option maxHeartbeats 12000000
set_option maxRecDepth 16384

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrlllrrrlrlrllllrrl : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.l.r.l.l.l.r.r.r.l.r.l.r.l.l.l.l.r.r.l.ok := by
  apply Task.checked _ 0x6e38db56a1c371c6dab0e0dd3a271cd69ad1ae4d720e1ba744e39ad35a35c9ae41c0d69ad35a35a6b43a744d86b4d69ad1ad35a1d3a26c1ecc7661d63ac19cc3d98ecc3ac7660cd80
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrlllrrrlrlrllllrrrl : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.l.r.l.l.l.r.r.r.l.r.l.r.l.l.l.l.r.r.r.l.ok := by
  apply Task.checked _ 0x6b4e9d661d3a1d3a3d066b4d9b19b0d69b3360d69d2f13361ad3666c0eb47a10d69accd69b361ad35b06b4d6c3a6b6078a0fa2ccf8bc4cdd261d5ac1d5a8eb41875d6c3ad0eb47a0c0
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrlllrrrlrlrllllrrrrl : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.l.r.l.l.l.r.r.r.l.r.l.r.l.l.l.l.r.r.r.r.l.ok := by
  apply Task.checked _ 0x733b1e13b1ad8763b0763ac2366e3760db1e8371e1b3c06d4db2366c6d9b0e1b38db361c1b3636cf81b60d9b1b6788db003c73878f07a3c26b635cc3b1b360eb1d611b36369d8749d38e90d5a9b2e66c1b38db1c3671b38366c6cd36c1b36366c00
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrlllrrrlrlrllllrrrrr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.l.r.l.l.l.r.r.r.l.r.l.r.l.l.l.l.r.r.r.r.r.ok := by
  apply Task.checked _ 0x6e70d8ed1da1d8ed0356b46b4d68758eb0eb1d60399cdb0e77039b61bb40e6d1bce06d8f5a01cd8d99e31b33c61b638f361c369c6d6c38039c6ce1ce39e075a3d0f47a06b4d68d69ad0eb1d8758eb01b937235b1d8763a1b63b0e9d0366ad46cce6366730d9c6d8e1b38d9c00
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrlllrrrlrlrllllrrrr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.l.r.l.l.l.r.r.r.l.r.l.r.l.l.l.l.r.r.r.r.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.l.r.l.l.l.r.r.r.l.r.l.r.l.l.l.l.r.r.r.r pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrlllrrrlrlrllllrrrrl pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrlllrrrlrlrllllrrrrr

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrlllrrrlrlrllllrrr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.l.r.l.l.l.r.r.r.l.r.l.r.l.l.l.l.r.r.r.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.l.r.l.l.l.r.r.r.l.r.l.r.l.l.l.l.r.r.r pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrlllrrrlrlrllllrrrl pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrlllrrrlrlrllllrrrr

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrlllrrrlrlrllllrr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.l.r.l.l.l.r.r.r.l.r.l.r.l.l.l.l.r.r.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.l.r.l.l.l.r.r.r.l.r.l.r.l.l.l.l.r.r pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrlllrrrlrlrllllrrl pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrlllrrrlrlrllllrrr

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrlllrrrlrlrllllr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.l.r.l.l.l.r.r.r.l.r.l.r.l.l.l.l.r.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.l.r.l.l.l.r.r.r.l.r.l.r.l.l.l.l.r pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrlllrrrlrlrllllrl pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrlllrrrlrlrllllrr

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrlllrrrlrlrllll : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.l.r.l.l.l.r.r.r.l.r.l.r.l.l.l.l.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.l.r.l.l.l.r.r.r.l.r.l.r.l.l.l.l pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrlllrrrlrlrlllll pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrlllrrrlrlrllllr

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrlllrrrlrlrlllrll : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.l.r.l.l.l.r.r.r.l.r.l.r.l.l.l.r.l.l.ok := by
  apply Task.checked _ 0x7368db435c366e1e0d9b1b5b06b706cdb0ec0d5ad35b0761d9b0e86b672c6cd0ecc3b4d10d69ad1cce4e6721b8cd98dc66cc39b3561c736387368e36700
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrlllrrrlrlrlllrlr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.l.r.l.l.l.r.r.r.l.r.l.r.l.l.l.r.l.r.ok := by
  apply Task.checked _ 0x1ad353969cb4359ce1b361b35c39c0db35a6b40d9b1cb939c721b6ad40d59ab51ce3939c781b66b4e81b366c36d80e66c6cd86ce6366c1cd6c39d0f47a06d8d69ad1d8ec06ce5c8f172762e439ad35399a733406cd8d93671b23c6788e9ad3a3b1d80d6c6b473566ad403c599d3a3a7431cb3a58cd69a9acd36478cf106b663666cd963606b4d9a66b363670d66e1ce0f160d69ab96738c60397272e473398e67306ccdc63666e30d66d8dd2361acdb1b1b00
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrlllrrrlrlrlllrl : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.l.r.l.l.l.r.r.r.l.r.l.r.l.l.l.r.l.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.l.r.l.l.l.r.r.r.l.r.l.r.l.l.l.r.l pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrlllrrrlrlrlllrll pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrlllrrrlrlrlllrlr

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrlllrrrlrlrlllrrl : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.l.r.l.l.l.r.r.r.l.r.l.r.l.l.l.r.r.l.ok := by
  apply Task.checked _ 0x1b65b26ce390db60ed87836ce586db06d8dc0de38f1c3c71e21b5a6b472d39681d9a36cd81b39672c36ad4d69a83a6da03b1c727638e474b3a586b4d4e5a72d0d99a6c9b336366701accd9b1b3606cd363566ad46cb365c835b360762e93cc58d9a366731b3361ce38d98d9c6c1b3635c3671c366c6b61ad8e03666cb365c8e59cb035a69b38d93671c7239c7274e39075a6b4035a6b47339399c86e33718dc66cc36c6ad4d69ad071cd9ab50e1b63566b4d438e6d8700
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrlllrrrlrlrlllrrrl : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.l.r.l.l.l.r.r.r.l.r.l.r.l.l.l.r.r.r.l.ok := by
  apply Task.checked _ 0x1cce4e5c8e6731cce60d99b8e1b337186b4db1d3a3a741b0d66d8e9d1d3a0d80
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrlllrrrlrlrlllrrrrl : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.l.r.l.l.l.r.r.r.l.r.l.r.l.l.l.r.r.r.r.l.ok := by
  apply Task.checked _ 0x75a3ad0eb475a0ce9d1d3a18d99b1b3706cd8d6c1ab66359b360d6c76074e8f43d1e81ad35a366731b3398359b31b3587663ac03ad1e87a3c19d3a3a7431ad8ec3a70d6c761d2358d69ad1b339359a1b358d9b0eb1d8035a6b6635ad3435b1e60d69ad9b1874ecc0f458d99b31b33661ace670d673381d6c3ac3ad1d6806b4e9d1d274e8c66ccd98d66cc3666ce1acd9c0eb1e1e3c00
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrlllrrrlrlrlllrrrrr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.l.r.l.l.l.r.r.r.l.r.l.r.l.l.l.r.r.r.r.r.ok := by
  apply Task.checked _ 0x6cda8d9ce1acd9c1b3670d66ce036cd69ad0367638e63c71cc3b1c7387638e701b66b4d680d5a9ab5a1acd9c359b38359b386b36701b66b4d681b8e71b1cce1b38dc371c0dad5a80e5b272e46cd9b0d9b360f361d9b01b635a6b4798f301b8ec761cf07636c39c1d3b0e760e6d86f00e6b4d68e672733901b2d9b0d9c6cd835a6cd86b4d6c1d6c3ad80db1ad35a3cc7980d9b1b363c35b1c366c7876381cd69ad1cce4e67200
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrlllrrrlrlrlllrrrr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.l.r.l.l.l.r.r.r.l.r.l.r.l.l.l.r.r.r.r.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.l.r.l.l.l.r.r.r.l.r.l.r.l.l.l.r.r.r.r pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrlllrrrlrlrlllrrrrl pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrlllrrrlrlrlllrrrrr

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrlllrrrlrlrlllrrr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.l.r.l.l.l.r.r.r.l.r.l.r.l.l.l.r.r.r.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.l.r.l.l.l.r.r.r.l.r.l.r.l.l.l.r.r.r pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrlllrrrlrlrlllrrrl pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrlllrrrlrlrlllrrrr

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrlllrrrlrlrlllrr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.l.r.l.l.l.r.r.r.l.r.l.r.l.l.l.r.r.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.l.r.l.l.l.r.r.r.l.r.l.r.l.l.l.r.r pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrlllrrrlrlrlllrrl pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrlllrrrlrlrlllrrr

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrlllrrrlrlrlllr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.l.r.l.l.l.r.r.r.l.r.l.r.l.l.l.r.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.l.r.l.l.l.r.r.r.l.r.l.r.l.l.l.r pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrlllrrrlrlrlllrl pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrlllrrrlrlrlllrr

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrlllrrrlrlrlll : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.l.r.l.l.l.r.r.r.l.r.l.r.l.l.l.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.l.r.l.l.l.r.r.r.l.r.l.r.l.l.l pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrlllrrrlrlrllll pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrlllrrrlrlrlllr

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrlllrrrlrlrllr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.ok := by
  apply Task.checked _ 0x6d9c73361ce38e71b036d83b3721e0e7336399cc3c71cc7638e606db06d96c9cb643c0e6e38e71b8371e1cec3c06d69ad1cb4e5a07726e436cd5a81b3b1c738770e39c1d8ec370ecd876c1d8f00dad35a3969cb40dcb71c3c5b8e06d9ad35a00
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrlllrrrlrlrll : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.l.r.l.l.l.r.r.r.l.r.l.r.l.l.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.l.r.l.l.l.r.r.r.l.r.l.r.l.l pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrlllrrrlrlrlll pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrlllrrrlrlrllr

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrlllrrrlrlrlr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.l.r.l.l.l.r.r.r.l.r.l.r.l.r.ok := by
  apply Task.checked _ 0x1cecd83d83b1f17c3872f4701bcc0de707874f2f13788376039672c69d8d9b370d9b839b873c039bc5e278b90366e4dc8e9d874e873a306d9b340e6ce71ce1e3c073cb939606cd9c78b0eb5a035ac7a59d2c61d3b3074eb30e9d01abd871e27b0e391d2ce9606ccd5cb93c5c8d61d9a1d9b18e86b97272e463b30eb4c741d2cd0ecd3606cd339bc586f2cd81b663b606d8dd9836c7681d3a3d0f4435e8b93c5c8d9a0d66b6663ac3a93a9d1d23475a680
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrlllrrrlrlrl : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.l.r.l.l.l.r.r.r.l.r.l.r.l.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.l.r.l.l.l.r.r.r.l.r.l.r.l pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrlllrrrlrlrll pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrlllrrrlrlrlr

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrlllrrrlrlrrl : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.l.r.l.l.l.r.r.r.l.r.l.r.r.l.ok := by
  apply Task.checked _ 0x6cec761363673398e6730e71ce1ce39c06d9ad35a03747a1d8ec26c73636678c6ccf186ce3b1c3671d8e036d5a80d99b1b8d9ce1b39c1b39c367380e6b4d68d726b901ec3e0cd8d9b91b3b1c359b638367361ad36c6e01cd69ad1ae4d7200fd199b0f4e8e9d0cd83acd87b1d87b066c0cf31e61e63cc187d3a3a743361e9d1d3a19b07b1d8763b066c3d8ec3b133606798f30f31e60c1eb475a1d68eb419d63ac3ac75830f5a3ad0eb475a0ceb1d61d63ac180
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrlllrrrlrlrrr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.l.r.l.l.l.r.r.r.l.r.l.r.r.r.ok := by
  apply Task.checked _ 0x735e3c23b1b9c6e3c1ce39e00da733b1d847726c366e3760e6c73ce0371e1b8e760039b1d372e70dce01b358ec6ce786cdc1ce39b800f8f0f133b3661d9e3c3e0c1e6c3ad98187575e3c3c7830ebc5983af1661e83075768ed0ec7a0c3af47a1e8980
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrlllrrrlrlrr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.l.r.l.l.l.r.r.r.l.r.l.r.r.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.l.r.l.l.l.r.r.r.l.r.l.r.r pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrlllrrrlrlrrl pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrlllrrrlrlrrr

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrlllrrrlrlr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.l.r.l.l.l.r.r.r.l.r.l.r.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.l.r.l.l.l.r.r.r.l.r.l.r pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrlllrrrlrlrl pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrlllrrrlrlrr

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrlllrrrlrl : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.l.r.l.l.l.r.r.r.l.r.l.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.l.r.l.l.l.r.r.r.l.r.l pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrlllrrrlrll pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrlllrrrlrlr

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrlllrrrlrrllll : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.l.r.l.l.l.r.r.r.l.r.r.l.l.l.l.ok := by
  apply Task.checked _ 0x7339399a3719cc6ccd8399c6ce1b38d86ccd8d9b0d9b1d80e6cd69ad03566cb91cb39721b6ad40d9a6a73363646b8e3935b1c7381cd9ad35a06b635a36d80db471b386e38e706cd9b0f0dc70db1e1b381b33635b0d6c760d6b1ad986b63b01b35a6b43969ad1b33663666cc06ce39371c723b172762e436ad46b4d4e5a6b406ce36371c3671e1b8e0d6c71d274e8e90d9ad35a1ad35a3666cc6b3603672c6b46d58d59ab00
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrlllrrrlrrlllr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.l.r.l.l.l.r.r.r.l.r.r.l.l.l.r.ok := by
  apply Task.checked _ 0x1b6c38dc636d866e30dad35a397272d071b566ac386d5a9ad350e36d1c0
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrlllrrrlrrlll : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.l.r.l.l.l.r.r.r.l.r.r.l.l.l.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.l.r.l.l.l.r.r.r.l.r.r.l.l.l pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrlllrrrlrrllll pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrlllrrrlrrlllr

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrlllrrrlrrllr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.l.r.l.l.l.r.r.r.l.r.r.l.l.r.ok := by
  apply Task.checked _ 0x75a37338d939c71ce0375b0366ce59cb076c0ec6cdc71e386e3c3c701bb341cd9cb3960ed0357638ec4ed871d23a59d2c1d69a1d9a6c3a1af345d27662e91b343b30eb4d1c0
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrlllrrrlrrll : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.l.r.l.l.l.r.r.r.l.r.r.l.l.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.l.r.l.l.l.r.r.r.l.r.r.l.l pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrlllrrrlrrlll pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrlllrrrlrrllr
