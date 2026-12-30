module

public import PeakReview.Proofs.MixZ20.Part0000

/-! Mixed root zero, proposed leaf ranks 18354259 through 18376286. Every instruction is checked by kernel reduction. -/

@[expose] public section

namespace StatePeaks.Proof.Mesh.Fast.M0

set_option maxHeartbeats 40000000
set_option maxRecDepth 32768

theorem part_lllrrrrrlrrlrrrrrrllrll : start.l.l.l.r.r.r.r.r.l.r.r.l.r.r.r.r.r.r.l.l.r.l.l.ok := by
  apply Work.checked _ 0x1b39730d9ccd83ad875ce036cd86d66b41da3ad80d746ba1e8f41b68dad83b1da03669b335873361acd8d9c69b34366c1b4da3669b3836c6d86ce36701b359ac366a6ccd60d9b3586cd66b406b3668d9b0d66b361ad0d9c6cd86d36399b0366cd86cd9b06cda366cd8039c763a1b39c1d8d69b2d90dad80d9ad86cd68799ce0f339c06d69b34366cd8d9c0ecd61d69b3406cd8d9c3e47720db361ad9b075b0ecd601ad358d9b1cc6ce360d9b0d69ac6cd8d9b0d9b1b381ad0dac6d8738e706d68dac3c71e380d69ad1b38d61ad35a3671b06cd9a6cd8359b36399b00d9a7334d61b1acd8d9c731ccd0d86d8da399b0db1b61b3606cd68d9b0d66b46cd8366cd61b35a6cc01cce70d9b0e6ad5a1db00
  decide +kernel

theorem part_lllrrrrrlrrlrrrrrrllrlrl : start.l.l.l.r.r.r.r.r.l.r.r.l.r.r.r.r.r.r.l.l.r.l.r.l.ok := by
  apply Work.checked _ 0x74db0e6d833ad87686369b1b1d38d835a7333661ac6cd366c67330d86d368e66c35a6cd80e71ce19d8f0c7338e7186cd9a36359b3361b0d9b1b361acd9a039b361cdb0736c39b06736c36d839d1b826cd8d9c366c730d9b1b361b3636703635b1b361b4d9b06cd8d9b0db1b3606872d93a36396c9d1a356a6b46cd86ccd98d72366c06d8f0dc70bc7878e13669b31b63639a1a6d398e6c36c6d87360c359a6b46c6cce635c8d1ad35a3668d66c6cb51ac03a71b0
  decide +kernel

theorem part_lllrrrrrlrrlrrrrrrllrlrr : start.l.l.l.r.r.r.r.r.l.r.r.l.r.r.r.r.r.r.l.l.r.l.r.r.ok := by
  apply Work.checked _ 0x1b33669b30d8e71b4e639b0636c6d1ac6d636c360d9ad1b361acd5a36686b366c369b1b360366cd866cd9b0c6d3638da6c706cd8d6366b46c366b61b3366c036c731b346d8d8d9b066d8d9b0e6c36c6e1cd831ccd358d9c6c7334363671cc73346cd8d98d9b1cc1b06b4e8d635a9d1b0d69a9b361ad35a366c07336399b0ce6c6c738e18d9a6b361b1acd8d9a6b0d8359ad1b1ad35a361acd9b0d66b46cd8036c71e30
  decide +kernel

theorem part_lllrrrrrlrrlrrrrrrllrlr : start.l.l.l.r.r.r.r.r.l.r.r.l.r.r.r.r.r.r.l.l.r.l.r.ok :=
  Work.join start.l.l.l.r.r.r.r.r.l.r.r.l.r.r.r.r.r.r.l.l.r.l.r (by decide +kernel) part_lllrrrrrlrrlrrrrrrllrlrl part_lllrrrrrlrrlrrrrrrllrlrr

theorem part_lllrrrrrlrrlrrrrrrllrl : start.l.l.l.r.r.r.r.r.l.r.r.l.r.r.r.r.r.r.l.l.r.l.ok :=
  Work.join start.l.l.l.r.r.r.r.r.l.r.r.l.r.r.r.r.r.r.l.l.r.l (by decide +kernel) part_lllrrrrrlrrlrrrrrrllrll part_lllrrrrrlrrlrrrrrrllrlr

theorem part_lllrrrrrlrrlrrrrrrllrr : start.l.l.l.r.r.r.r.r.l.r.r.l.r.r.r.r.r.r.l.l.r.r.ok := by
  apply Work.checked _ 0x79c3a3cd87435a369e38f1c2e673136ce1d87366c36d819db0ed0e6d86db021d356a6c6b8e5c8dc72e40399d2766c5cc9e3d0f1e0bb47841b4eb36396d1ac03b1d1d3a1a9cb3a5a369b46cd8d9c366c1c74e8d9b1b361b6367031b5a36b0da36b46d687035a6e365a371b2d0d9ac6cd601d38e93cd66cd839ad9c0cecd875b0635a6d1b1b93a340d69e969cb46ccd600
  decide +kernel

theorem part_lllrrrrrlrrlrrrrrrllr : start.l.l.l.r.r.r.r.r.l.r.r.l.r.r.r.r.r.r.l.l.r.ok :=
  Work.join start.l.l.l.r.r.r.r.r.l.r.r.l.r.r.r.r.r.r.l.l.r (by decide +kernel) part_lllrrrrrlrrlrrrrrrllrl part_lllrrrrrlrrlrrrrrrllrr

theorem part_lllrrrrrlrrlrrrrrrll : start.l.l.l.r.r.r.r.r.l.r.r.l.r.r.r.r.r.r.l.l.ok :=
  Work.join start.l.l.l.r.r.r.r.r.l.r.r.l.r.r.r.r.r.r.l.l (by decide +kernel) part_lllrrrrrlrrlrrrrrrlll part_lllrrrrrlrrlrrrrrrllr

theorem part_lllrrrrrlrrlrrrrrrlr : start.l.l.l.r.r.r.r.r.l.r.r.l.r.r.r.r.r.r.l.r.ok := by
  apply Work.checked _ 0x1d38e9c34f1e1e8f41e63cc3a741b36366c366c6cd83669b360e9c763b03669b361b1b36369b403e3a3b1e43b1d1d3a0e66cd86cdc6c1b36366c1ce3b1d81b3636c3639c6d3600d9a5e3c8e70d98d99b68db43746b681ae9d1d3a01e9d1ce1b31b336d1d86b68d6b60365b4da3a6d003665acdc6e1e3c0ed1da1e3d01ad3b4d68ec76035d8ec3b1e601f3c39c1d3a360d7b1d874e81e9d1b00
  decide +kernel

theorem part_lllrrrrrlrrlrrrrrrl : start.l.l.l.r.r.r.r.r.l.r.r.l.r.r.r.r.r.r.l.ok :=
  Work.join start.l.l.l.r.r.r.r.r.l.r.r.l.r.r.r.r.r.r.l (by decide +kernel) part_lllrrrrrlrrlrrrrrrll part_lllrrrrrlrrlrrrrrrlr

theorem part_lllrrrrrlrrlrrrrrrrll : start.l.l.l.r.r.r.r.r.l.r.r.l.r.r.r.r.r.r.r.l.l.ok := by
  apply Work.checked _ 0x738d68b9c7386b6366b0d6c6b6074da3a740e9c9ad17339c366b1acd686cd6366b0369b46d8dcc0356b4cda6b61b4da0e9d1ce81ab5a71ad8d6c36c6b6074e8e9d00d9b47361cd8dc1ce39e0738e70d9b1b3606cd8d9b0d9b1b360d6c6cd86cd6c0ed8369ad86cda1b3639b07339c06b6366c369ad8366d1b360e71e3c0e9b473a1b8d8d9b80d9b1b3586cd8d9b06cd8d9b0d9b1b3607b06cd8d9b0d6c6cd8369ad86cda0d9ce01b8d8d9c39c738366d1cb66c0d6c6cd86cda1b3636c1b639b1cd81cd8dc371b0e71ce0366c6d1b8d878f0e781ce35a365b3606cd8d9b0d6c6cd8359b361b360ec6b366c0da6b61b361b3637078e3c7800
  decide +kernel

theorem part_lllrrrrrlrrlrrrrrrrlrll : start.l.l.l.r.r.r.r.r.l.r.r.l.r.r.r.r.r.r.r.l.r.l.l.ok := by
  apply Work.checked _ 0x6da36b60ec760f1d873c0f1b873c1cf0e7035b1ad1b358d9b06cd8e66cd81b636d0db1b3606cd8da6b439b1b360dc6d86cd9c03c7478f0738e706cd8d96c9b2d90e9b366c035ad86cd73076c3ad81d8eb60ec7606e8dd0f1e83b1d873c06b35a366c3669b361ccd83671b361b4d8d66cc0dad86cd9ac1b368d9ad80d6c6cd86cd6366c1b35a399b3606d8d9ad8366c6cd80738ec760d9ce0db1ab4d96c87366cd00
  decide +kernel

theorem part_lllrrrrrlrrlrrrrrrrlrlr : start.l.l.l.r.r.r.r.r.l.r.r.l.r.r.r.r.r.r.r.l.r.l.r.ok := by
  apply Work.checked _ 0x6cd8d6366b1b0e66b61b38d6c0d9b46cd6c1b36366d0369c6b6386ce36741cd8d9b0d9c6cd80d66cd1b1b34d66c361b358d9b0d66cd1b3606b66c366cd836b46d9b01b3636366b1b0da6c6b635a0db1b3586d8db40367386d876b43d0359b346c6cd3666c361b4d8d6c36c6d1ad06b366c366b1b360d9ad86cd9b01b358e366cd18e671b38e0d9b46b635b06cd8d9b406b363666b0d8d9a6cc6d8d8d9a1a3669acd86cd1acd8d99ac35a0d9b361ad3366c1b366c366cd80d69b3466cd399b0c6cd636359b346c1b358d99ac366b61b366c01ae636c3d4780
  decide +kernel

theorem part_lllrrrrrlrrlrrrrrrrlrl : start.l.l.l.r.r.r.r.r.l.r.r.l.r.r.r.r.r.r.r.l.r.l.ok :=
  Work.join start.l.l.l.r.r.r.r.r.l.r.r.l.r.r.r.r.r.r.r.l.r.l (by decide +kernel) part_lllrrrrrlrrlrrrrrrrlrll part_lllrrrrrlrrlrrrrrrrlrlr

theorem part_lllrrrrrlrrlrrrrrrrlrr : start.l.l.l.r.r.r.r.r.l.r.r.l.r.r.r.r.r.r.r.l.r.r.ok := by
  apply Work.checked _ 0x6d6c3ad83d87b03a746b4369c6d3c86ce366c3369c6d8e18d99b31c6cd8d69b0c1ce39c366b1acd686cd6366b00edc1ee07b43ce0733939686b3c6723b1e1d8f05e3c3c7826cd36366c6d0ce731cd1b8d9c39b060d6b46b35a359ad0d71ad1ae365a00f279873869d3cc3a74366c71b33670e1ad8e366c7035a71ad8d9ac36c6b601e63cc3a74393c673878ce986cd8d66c38d69b1ccd8d9a1c36c6c6d1b58db0da06b936366b1b35686b6366c00
  decide +kernel

theorem part_lllrrrrrlrrlrrrrrrrlr : start.l.l.l.r.r.r.r.r.l.r.r.l.r.r.r.r.r.r.r.l.r.ok :=
  Work.join start.l.l.l.r.r.r.r.r.l.r.r.l.r.r.r.r.r.r.r.l.r (by decide +kernel) part_lllrrrrrlrrlrrrrrrrlrl part_lllrrrrrlrrlrrrrrrrlrr

theorem part_lllrrrrrlrrlrrrrrrrl : start.l.l.l.r.r.r.r.r.l.r.r.l.r.r.r.r.r.r.r.l.ok :=
  Work.join start.l.l.l.r.r.r.r.r.l.r.r.l.r.r.r.r.r.r.r.l (by decide +kernel) part_lllrrrrrlrrlrrrrrrrll part_lllrrrrrlrrlrrrrrrrlr

theorem part_lllrrrrrlrrlrrrrrrrr : start.l.l.l.r.r.r.r.r.l.r.r.l.r.r.r.r.r.r.r.r.ok := by
  apply Work.checked _ 0x1ec79874e8364f1e1cf078f0e9d06cd8db1b0d66b0f1d86e370359ac6c738e700f31e61d3a1b31e3c3c783d1e874e8366c6d1b3636706ccd9a1d8ec3b47606ccd9a3639b1d3a00d99738e70d98d99b8dc39e06b9c6c06ce2e787386cc6ccdc6e86e37035ce8e7003665cb9c73839e1ce06ccb65e3c39e078f0f1e01af38e70738d835e71ce0e9d1b00
  decide +kernel

theorem part_lllrrrrrlrrlrrrrrrr : start.l.l.l.r.r.r.r.r.l.r.r.l.r.r.r.r.r.r.r.ok :=
  Work.join start.l.l.l.r.r.r.r.r.l.r.r.l.r.r.r.r.r.r.r (by decide +kernel) part_lllrrrrrlrrlrrrrrrrl part_lllrrrrrlrrlrrrrrrrr

theorem part_lllrrrrrlrrlrrrrrr : start.l.l.l.r.r.r.r.r.l.r.r.l.r.r.r.r.r.r.ok :=
  Work.join start.l.l.l.r.r.r.r.r.l.r.r.l.r.r.r.r.r.r (by decide +kernel) part_lllrrrrrlrrlrrrrrrl part_lllrrrrrlrrlrrrrrrr

theorem part_lllrrrrrlrrlrrrrr : start.l.l.l.r.r.r.r.r.l.r.r.l.r.r.r.r.r.ok :=
  Work.join start.l.l.l.r.r.r.r.r.l.r.r.l.r.r.r.r.r (by decide +kernel) part_lllrrrrrlrrlrrrrrl part_lllrrrrrlrrlrrrrrr

theorem part_lllrrrrrlrrlrrrr : start.l.l.l.r.r.r.r.r.l.r.r.l.r.r.r.r.ok :=
  Work.join start.l.l.l.r.r.r.r.r.l.r.r.l.r.r.r.r (by decide +kernel) part_lllrrrrrlrrlrrrrl part_lllrrrrrlrrlrrrrr

theorem part_lllrrrrrlrrrll : start.l.l.l.r.r.r.r.r.l.r.r.r.l.l.ok := by
  apply Work.checked _ 0x6b3b8b476c5a1ec76172763b0b7106ce706b535d43876c5c8ed8b90f63b0b9c4ec761738836738359ac758eb0707b3631d1d9b18f38c1d9b18e8ecd8c79c606cd835d46ba1b83d9b18ecd8c3b3631d9b183b3631d9b18766c63b3630366c1e58ecb43b2ce786683673806cd8736c8e719ad36a330359db1723b62d0f63b0b7139d16e20d9ce0d66a758eb070ed2d1e5a1dc5b89b2d906ce706ad4eb1d60e0f66c63b3630ecd8c766c60ecd8c766c61d9b18ecd8c0d9b07968f2d0f3b0ce4e7619c8367381ecd8c766c61da63b4c1d9b18ecd8c3b3631d9b181b360f2d1e5a1e74669ce3341b39c0366c39b26b646ad4d5ca3c3356a72b9476180
  decide +kernel

theorem part_lllrrrrrlrrrlr : start.l.l.l.r.r.r.r.r.l.r.r.r.l.r.ok := by
  apply Work.checked _ 0x6b4d9b1c4d69b4da36236666ccc76c333b61c61b5a19b3336663b61c676c38c366ad0c35a6d368d26b4da74646cccd998ed8719db0e30d9ad0cd999ccc7638ce7186d6860
  decide +kernel

theorem part_lllrrrrrlrrrl : start.l.l.l.r.r.r.r.r.l.r.r.r.l.ok :=
  Work.join start.l.l.l.r.r.r.r.r.l.r.r.r.l (by decide +kernel) part_lllrrrrrlrrrll part_lllrrrrrlrrrlr

theorem part_lllrrrrrlrrrrlllll : start.l.l.l.r.r.r.r.r.l.r.r.r.r.l.l.l.l.l.ok := by
  apply Work.checked _ 0x1ad3a7463b0d69d3a31c35a973b0c9ad35a741ab535a3b1d86e18da69ad35a03a5d31d4eb06cd87274ce98eb1d60d9b0db1874ec8ce9da4635a791d3a3833b319d98d1af11d9b613b36c360e7906b4e65cc8e974c762eb106c0
  decide +kernel

theorem part_lllrrrrrlrrrrllllr : start.l.l.l.r.r.r.r.r.l.r.r.r.r.l.l.l.l.r.ok := by
  apply Work.checked _ 0x1d9c63b38d0f27a43b39c38e71ce1b0e5b620e5c9d8bcc61d4ea3b89d9c60370ece347671b0766c63b363079c738731ce39c3986cd8cd9ce1c072e4f319e630ea751d9c63b38c06ba4db039726b4b7445ba33e48f176274793b88d823db0ceb4d9b07835c8ec675a6ce0e1ad0e99d3878bad861d33c9c3c5db0c06d721ecd8d9b0761d9b1b360f3078ceb618799c9b360f0eccd98d9b075c0f19dad0c1d38e9c3b361e1d9b0ec0f271e4e1d69b360f0eb4d9b07600d725ba26ccda74072d3745b88b6d2e93978c71cbc63060
  decide +kernel

theorem part_lllrrrrrlrrrrllll : start.l.l.l.r.r.r.r.r.l.r.r.r.r.l.l.l.l.ok :=
  Work.join start.l.l.l.r.r.r.r.r.l.r.r.r.r.l.l.l.l (by decide +kernel) part_lllrrrrrlrrrrlllll part_lllrrrrrlrrrrllllr

theorem part_lllrrrrrlrrrrlllrllllll : start.l.l.l.r.r.r.r.r.l.r.r.r.r.l.l.l.r.l.l.l.l.l.l.ok := by
  apply Work.checked _ 0x7cce6366c39c731ccd8369b46e63681d9b1b3606b56a6ad472d35a399a73340ed81d6c6d1b36366c1b4d8da6d03b36366c0d6b35a3666cd0d69ad1ad35a075b3601e71cc738d8738e639c7381b9c3730d74e1b9c03ab535728d9b4d035ab5356a8f19a733476334f19a07a0ecd8d9b0d9b1b360db1b61b98db01d5a9ad35a1b36072d666cd1acb59a1ccd366c39c69b35036d9c01db18e8eb4d68e5c9ae4366c1d9b1b40ed8c747569ad35a1b360ecd8d80ecd8c791e67273391d38e4e9c7306d368dc9b903b36366c0766c63c8ece4d68e71cc73398369b46e4da0766c6cd800
  decide +kernel

theorem part_lllrrrrrlrrrrlllrlllllrll : start.l.l.l.r.r.r.r.r.l.r.r.r.r.l.l.l.r.l.l.l.l.l.r.l.l.ok := by
  apply Work.checked _ 0x766c63b3630f38e70d9ce0dd1e3b06e39c0db1b61b9c36c079c7386ce61d38ec7439c7381b636c37386d803b34c766c61d9b1b361b370e6c1b63636c6d80ecd8d9b0d9cc6cd836c6c6d8db003ce2d91d9a73361ad81dd1cec1b8dc1bc7836e06ce9d0d9ce0ec791ce80f4e8ec760e71ce0ec7476c3b81ce8f1e035d386e706cf2743674e007568ecd98d83cd8e6c36c6d836c6d86e8dc079c7386cd8738e70dc6e06d8db0dce1b9800
  decide +kernel

theorem part_lllrrrrrlrrrrlllrlllllrlr : start.l.l.l.r.r.r.r.r.l.r.r.r.r.l.l.l.r.l.l.l.l.l.r.l.r.ok := by
  apply Work.checked _ 0x79c731e38e703b8dc366c371b86cd837386d86e70dce00d9b16d396e2369e43a6db11cf20dc6ad86cd686e356a366b501b62d69b8b1ace5a1ab4db1635a72d0738d9c39c6b83c786b8dc1ce359b003ccd39c68766c6cd873639b06d8db0db1b601b362e746c73361b3639b0e6d1cd80db16cd68d9b435a72e46cda0d9b1b361b35a366c00eae647c6c7361b636c1b39c39b83746e8079e4731ce1b373239b50db646dc80d9b16ad4db16356a72c396a7629b53960f1e1ae370738d5b078f0d996e0dc6ad60075a3cd8e6c3b1d836c6d86e3700ecd398e6d1ce8768ec06cd8b5a6b46d386d3a3a706cd5a366b4366ad46cd6800
  decide +kernel

theorem part_lllrrrrrlrrrrlllrlllllrl : start.l.l.l.r.r.r.r.r.l.r.r.r.r.l.l.l.r.l.l.l.l.l.r.l.ok :=
  Work.join start.l.l.l.r.r.r.r.r.l.r.r.r.r.l.l.l.r.l.l.l.l.l.r.l (by decide +kernel) part_lllrrrrrlrrrrlllrlllllrll part_lllrrrrrlrrrrlllrlllllrlr

theorem part_lllrrrrrlrrrrlllrlllllrr : start.l.l.l.r.r.r.r.r.l.r.r.r.r.l.l.l.r.l.l.l.l.l.r.r.ok := by
  apply Work.checked _ 0x1
  decide +kernel

theorem part_lllrrrrrlrrrrlllrlllllr : start.l.l.l.r.r.r.r.r.l.r.r.r.r.l.l.l.r.l.l.l.l.l.r.ok :=
  Work.join start.l.l.l.r.r.r.r.r.l.r.r.r.r.l.l.l.r.l.l.l.l.l.r (by decide +kernel) part_lllrrrrrlrrrrlllrlllllrl part_lllrrrrrlrrrrlllrlllllrr

theorem part_lllrrrrrlrrrrlllrlllll : start.l.l.l.r.r.r.r.r.l.r.r.r.r.l.l.l.r.l.l.l.l.l.ok :=
  Work.join start.l.l.l.r.r.r.r.r.l.r.r.r.r.l.l.l.r.l.l.l.l.l (by decide +kernel) part_lllrrrrrlrrrrlllrllllll part_lllrrrrrlrrrrlllrlllllr

theorem part_lllrrrrrlrrrrlllrllllr : start.l.l.l.r.r.r.r.r.l.r.r.r.r.l.l.l.r.l.l.l.l.r.ok := by
  apply Work.checked _ 0x1f66987b3305b23d9b18ec8eb631e43b358c75b18766c63b630366c0
  decide +kernel

theorem part_lllrrrrrlrrrrlllrllll : start.l.l.l.r.r.r.r.r.l.r.r.r.r.l.l.l.r.l.l.l.l.ok :=
  Work.join start.l.l.l.r.r.r.r.r.l.r.r.r.r.l.l.l.r.l.l.l.l (by decide +kernel) part_lllrrrrrlrrrrlllrlllll part_lllrrrrrlrrrrlllrllllr

theorem part_lllrrrrrlrrrrlllrlllrll : start.l.l.l.r.r.r.r.r.l.r.r.r.r.l.l.l.r.l.l.l.r.l.l.ok := by
  apply Work.checked _ 0x7d334e9c723a669d38e43726e46e6374c0799b360766ad4d5a831e9c78c738e61d38f18e71e306e4dc8dd31b980ecd8d9b036b53a8e5729cae50781ec669d8e391d8cd3b1c721ae635d30e5cc72ec603b359ad036d5a9ab5063d38f139c78c3b1c789d3a3c60d74e1ba706ba70d74e01d5a9ab51b35b01ba9d472bc5395e283c0766c63a3cae58e572d0d9b4da076c0eb631d1e5a6b472d39686cda683ccdb00ecd631e4795ccd1cae6686d372369b903b60766c63c8f4cd3a668e99a74e343726e46e63720766cd800
  decide +kernel

theorem part_lllrrrrrlrrrrlllrlllrlrlll : start.l.l.l.r.r.r.r.r.l.r.r.r.r.l.l.l.r.l.l.l.r.l.r.l.l.l.ok := by
  apply Work.checked _ 0x1f47a16c8f4e3a70f27474e8366c0f68f3363683b36399b307666cc7336700f1d69c1d9b360ecd8d9b00eb99a1e669b360f3398d9b1b3601db0ecd6875a6ce600e9d1d9b1b0ecd8e074e3b3631d6c60799ce1ad83acdb1b436c0ecd361d9b31b007b36361e61d9cd838766c70ecc3b36c1e07671b361ad83b30ecd9b41c3b363687661e6c6cd60f01cced8c74399d98e83a71d9b18e874e3b3631e400f8e2d91e71cc74e39c1b36079d9876c3b35a06ec3c766c07a3ad8766b40f1d8ed80738ed31da60d9e4f20ece1d9b18758ed300f663b30ecda1e0ecc791d9c3b03b4e1d9875a6cd83c1d98ecc3b361db00e5d98e86ba741ce3ad8c790e67663c800
  decide +kernel

theorem part_lllrrrrrlrrrrlllrlllrlrllr : start.l.l.l.r.r.r.r.r.l.r.r.r.r.l.l.l.r.l.l.l.r.l.r.l.l.r.ok := by
  apply Work.checked _ 0x1d9b1e3863ad3968c3da63b30ecd8d9b0766c6b603c9d1d69b43b4d80ecc75b18766c6ce60ece6366c0763b4c3ad366c1d9b1b3600d9d98f21b3a741ce3ad8c75b18367698ecc01f2747670e1d3a3b387076c63a3b36c1c3b31d1dc6d0f01ba6374c3979386ba7003b339c31d9ac61e9d1d9c3b381d3a3b1d81d3c8ecda1d9b40e74770ece01b3a74373836793a1b3a7403d3a3cc70e9c76383a74769b0ec1d3a3ce1d80dcc6e61ae9c35d3800
  decide +kernel

theorem part_lllrrrrrlrrrrlllrlllrlrll : start.l.l.l.r.r.r.r.r.l.r.r.r.r.l.l.l.r.l.l.l.r.l.r.l.l.ok :=
  Work.join start.l.l.l.r.r.r.r.r.l.r.r.r.r.l.l.l.r.l.l.l.r.l.r.l.l (by decide +kernel) part_lllrrrrrlrrrrlllrlllrlrlll part_lllrrrrrlrrrrlllrlllrlrllr

theorem part_lllrrrrrlrrrrlllrlllrlrlrl : start.l.l.l.r.r.r.r.r.l.r.r.r.r.l.l.l.r.l.l.l.r.l.r.l.r.l.ok := by
  apply Work.checked _ 0x1e717c388eeb83d1ec0dd878ed80de8c6f1e039d1d66c3b30738ece1d981d6c3cd8d83b4769b003b4dc8da6e90da6d0dd6cd06b64e8d9b66c06ed835a71b8cec06f473b0378db1c01b2dc65ab26ad91d9b1b360f0dc4ecd6876c1bb0c3b366c1e1b89d6cd0ed8374600f38b9c47786f06e3781b98db06e3b1d983678e83c7661cec01e6db311cdd21d8ec1bd0d96b6338371ad990db5b11b6b880e6c5b2d8d4d969ca396972d3943ad876c1adb0c763b0d71c1db0ed835d863c76c1b38d800
  decide +kernel

theorem part_lllrrrrrlrrrrlllrlllrlrlrrl : start.l.l.l.r.r.r.r.r.l.r.r.r.r.l.l.l.r.l.l.l.r.l.r.l.r.r.l.ok := by
  apply Work.checked _ 0x7671ce1ba3c3c703ce8f1d839c73837478ec1b8e780d74e86e706ce9d0d74e80366c5b535ac5b366c236a6d2d9b10db272d9b3611b936b5a20f1dc1cb8d6d81bc356b81bb60d996ccec0de1acb97006e2d71e1b26b363961ae3c35356c72c1dc3b0db618ec761b8e0ecd8766c1b6c31d8ee0d71c00
  decide +kernel

theorem part_lllrrrrrlrrrrlllrlllrlrlrrr : start.l.l.l.r.r.r.r.r.l.r.r.r.r.l.l.l.r.l.l.l.r.l.r.l.r.r.r.ok := by
  apply Work.checked _ 0x77a1bc1ce1bb30dd0f61f00f63a3b361db03a7476c3b603c79876c3b606e8f61db00d9d98e86ce9d0738ecc7660e67663c80366c5b66743666cd8d85b3836cce1acd9b0b6e10dae38792f11b593a5b9d083ad61d69b3606b6335b3435ad366c0768ecd83699d86b66d01e8eb366c0d9b1c6d686cd66cd80e766b41b34e3a3666b5a006b6d8669aec38d1bb0cb5d1c6875a6b60f0f13b361d86db0c3b36366c1e1b89d9ad0ed836d8600
  decide +kernel

theorem part_lllrrrrrlrrrrlllrlllrlrlrr : start.l.l.l.r.r.r.r.r.l.r.r.r.r.l.l.l.r.l.l.l.r.l.r.l.r.r.ok :=
  Work.join start.l.l.l.r.r.r.r.r.l.r.r.r.r.l.l.l.r.l.l.l.r.l.r.l.r.r (by decide +kernel) part_lllrrrrrlrrrrlllrlllrlrlrrl part_lllrrrrrlrrrrlllrlllrlrlrrr

theorem part_lllrrrrrlrrrrlllrlllrlrlr : start.l.l.l.r.r.r.r.r.l.r.r.r.r.l.l.l.r.l.l.l.r.l.r.l.r.ok :=
  Work.join start.l.l.l.r.r.r.r.r.l.r.r.r.r.l.l.l.r.l.l.l.r.l.r.l.r (by decide +kernel) part_lllrrrrrlrrrrlllrlllrlrlrl part_lllrrrrrlrrrrlllrlllrlrlrr

theorem part_lllrrrrrlrrrrlllrlllrlrl : start.l.l.l.r.r.r.r.r.l.r.r.r.r.l.l.l.r.l.l.l.r.l.r.l.ok :=
  Work.join start.l.l.l.r.r.r.r.r.l.r.r.r.r.l.l.l.r.l.l.l.r.l.r.l (by decide +kernel) part_lllrrrrrlrrrrlllrlllrlrll part_lllrrrrrlrrrrlllrlllrlrlr

theorem part_lllrrrrrlrrrrlllrlllrlrr : start.l.l.l.r.r.r.r.r.l.r.r.r.r.l.l.l.r.l.l.l.r.l.r.r.ok := by
  apply Work.checked _ 0x1
  decide +kernel

theorem part_lllrrrrrlrrrrlllrlllrlr : start.l.l.l.r.r.r.r.r.l.r.r.r.r.l.l.l.r.l.l.l.r.l.r.ok :=
  Work.join start.l.l.l.r.r.r.r.r.l.r.r.r.r.l.l.l.r.l.l.l.r.l.r (by decide +kernel) part_lllrrrrrlrrrrlllrlllrlrl part_lllrrrrrlrrrrlllrlllrlrr

theorem part_lllrrrrrlrrrrlllrlllrl : start.l.l.l.r.r.r.r.r.l.r.r.r.r.l.l.l.r.l.l.l.r.l.ok :=
  Work.join start.l.l.l.r.r.r.r.r.l.r.r.r.r.l.l.l.r.l.l.l.r.l (by decide +kernel) part_lllrrrrrlrrrrlllrlllrll part_lllrrrrrlrrrrlllrlllrlr

theorem part_lllrrrrrlrrrrlllrlllrr : start.l.l.l.r.r.r.r.r.l.r.r.r.r.l.l.l.r.l.l.l.r.r.ok := by
  apply Work.checked _ 0x1f66c61ecd8c16c8f66c63b30ecd8c7643cb4e6730c766c61d66b463b3630366c0
  decide +kernel

theorem part_lllrrrrrlrrrrlllrlllr : start.l.l.l.r.r.r.r.r.l.r.r.r.r.l.l.l.r.l.l.l.r.ok :=
  Work.join start.l.l.l.r.r.r.r.r.l.r.r.r.r.l.l.l.r.l.l.l.r (by decide +kernel) part_lllrrrrrlrrrrlllrlllrl part_lllrrrrrlrrrrlllrlllrr

theorem part_lllrrrrrlrrrrlllrlll : start.l.l.l.r.r.r.r.r.l.r.r.r.r.l.l.l.r.l.l.l.ok :=
  Work.join start.l.l.l.r.r.r.r.r.l.r.r.r.r.l.l.l.r.l.l.l (by decide +kernel) part_lllrrrrrlrrrrlllrllll part_lllrrrrrlrrrrlllrlllr

theorem part_lllrrrrrlrrrrlllrllrlll : start.l.l.l.r.r.r.r.r.l.r.r.r.r.l.l.l.r.l.l.r.l.l.l.ok := by
  apply Work.checked _ 0x1d9b1ccd8738e706ce0ecd8d9b0e673836703b36635b0d9b0766cc6b61b3603d9ad0eb35683b1d60e71ce0eb4766b0763b0738e703ad31d698763ad306ce707598eb4d83b1d660e71ce00e99d31d9b60e63b3687307968f2d0ecd9b0e71ce0d9c1d9b31ce39c1b300
  decide +kernel

theorem part_lllrrrrrlrrrrlllrllrllr : start.l.l.l.r.r.r.r.r.l.r.r.r.r.l.l.l.r.l.l.r.l.l.r.ok := by
  apply Work.checked _ 0x7b366399b38366c1d9b31acd9b06cd6075a6b61b360eb6366c366c06b666cd86cd8d69b073366366c6cd80db335a366c6b360d66b1b3635a035b36399cc35a6cd81b66c6ccd986b4d9b0079b1ce1d8ec1b38e703b34d9b0d9b1b8d83669b636c03b8e39c36730766cc6b366c1b369b00ec5b36365a9ad0da6c72d939720d9b1b361b8d8d71b01ad9b1acd61b363659ad06cd8d9b0e71b1ce3601d8b9c6ce1ce3a706ccd98d9c6cd80d6cd8d9b0d9b1ad360d99b31b36366c007663b23c9d0ecd8d9b30d9b30766c6cd61b360766b46cd83b4d6c366c03b3631d6c61da63b21d99b361b3639c6c1b8d8db1b603b34d9b0d9b1ccd8369b1b4da03b36399b30d9b381d9b1acd9b073367000
  decide +kernel

theorem part_lllrrrrrlrrrrlllrllrll : start.l.l.l.r.r.r.r.r.l.r.r.r.r.l.l.l.r.l.l.r.l.l.ok :=
  Work.join start.l.l.l.r.r.r.r.r.l.r.r.r.r.l.l.l.r.l.l.r.l.l (by decide +kernel) part_lllrrrrrlrrrrlllrllrlll part_lllrrrrrlrrrrlllrllrllr

theorem part_lllrrrrrlrrrrlllrllrlrl : start.l.l.l.r.r.r.r.r.l.r.r.r.r.l.l.l.r.l.l.r.l.r.l.ok := by
  apply Work.checked _ 0x1d9b1ce3a741ce39c1b360ecd8e71d30e71ce0d9c0eb64d6cc38766cc6b586d80f5a6b43ab4e5b20ec769b40e71cec0eb4d6875a6ad41d8ed3681ce39d80e99d93ad21c7693d23b1d69836c03a674c769b60d98ecdb0730765a3b2d0ecce66c39c7383670766cd8738e706ce00
  decide +kernel

theorem part_lllrrrrrlrrrrlllrllrlrrll : start.l.l.l.r.r.r.r.r.l.r.r.r.r.l.l.l.r.l.l.r.l.r.r.l.l.ok := by
  apply Work.checked _ 0x1d9b18ed8c3ad8c76c60ecd8e71b0e71b1d3a39c0d9a6d8db01d69b1cb4d686cd681d99b361b36366c1b36c6c0eb3635a6b4366b00ecd8c766c61d9b18ecd8c1e9d1ce1d9c3cc3b1d81d3a3a743ad8da1da6c1d9c3b3806e70dce0d9d3a1b3a700f4ce6399cc3a71d387638ec70369b46e4dc80ecd8e71cc39c738763b0e7036c6d86e70db01d9b1ccd8738e70ec71ce06d368dc9b400
  decide +kernel

theorem part_lllrrrrrlrrrrlllrllrlrrlrl : start.l.l.l.r.r.r.r.r.l.r.r.r.r.l.l.l.r.l.l.r.l.r.r.l.r.l.ok := by
  apply Work.checked _ 0x77478ee078de06f1e0dce074e8e70e7473a03d38e70ece1d8763b03a7474e8766c3b60ed87700e9c7386ba74374e00f8dc39b0db1b60e71b1b8dc0799b1ce39c1ce39c3c761ce0733637386e600ec5ae8d6d8356b60d9b1b61c6cdb06d8da2d9c0d99c6b6c1ab5c1acd6366ce0b6760d9b1b3616d8e03b387670763b06b66d0db4d835ce1b981d9b0ecd83b61d9c0e5b366c1ad69ad81adb0d6cd801aed8676386b46db0cdb61c35c8798e3b1c399d30ecd8787670ec1e33b8601d8b5b1b1b38b6663997321ad70d68d9b45b3626b8b6710738e70db1b61ce0f1d87386b8d6e0dc6e00d78e39c365ac371e1b386cb960e71ce1d3398763b0e70ec673800
  decide +kernel

theorem part_lllrrrrrlrrrrlllrllrlrrlrr : start.l.l.l.r.r.r.r.r.l.r.r.r.r.l.l.l.r.l.l.r.l.r.r.l.r.r.ok := by
  apply Work.checked _ 0x766c74e8e706e370f1d87381b3639c6c0ecd8e71ce0e71b1d8e8e7035a738d80eccd9b0e71b8d83666cd81d9a6cd86cd8e71b06b366c035b63b0e70d99b1b61cccd835e1b706e3706cd8e3c39b60d99c6ce039c73874e8e70763b0e70db387986d8e806e99cc6b47633b1c35a1cb4d68e99cc72e406b99b1ab635a1b8d8e65b31ab506cd8d9b0e71b1ce36036cd8d68e71b1b2d60d69ad1ccd8e5a00
  decide +kernel

theorem part_lllrrrrrlrrrrlllrllrlrrlr : start.l.l.l.r.r.r.r.r.l.r.r.r.r.l.l.l.r.l.l.r.l.r.r.l.r.ok :=
  Work.join start.l.l.l.r.r.r.r.r.l.r.r.r.r.l.l.l.r.l.l.r.l.r.r.l.r (by decide +kernel) part_lllrrrrrlrrrrlllrllrlrrlrl part_lllrrrrrlrrrrlllrllrlrrlrr

theorem part_lllrrrrrlrrrrlllrllrlrrl : start.l.l.l.r.r.r.r.r.l.r.r.r.r.l.l.l.r.l.l.r.l.r.r.l.ok :=
  Work.join start.l.l.l.r.r.r.r.r.l.r.r.r.r.l.l.l.r.l.l.r.l.r.r.l (by decide +kernel) part_lllrrrrrlrrrrlllrllrlrrll part_lllrrrrrlrrrrlllrllrlrrlr

theorem part_lllrrrrrlrrrrlllrllrlrrr : start.l.l.l.r.r.r.r.r.l.r.r.r.r.l.l.l.r.l.l.r.l.r.r.r.ok := by
  apply Work.checked _ 0x1
  decide +kernel

theorem part_lllrrrrrlrrrrlllrllrlrr : start.l.l.l.r.r.r.r.r.l.r.r.r.r.l.l.l.r.l.l.r.l.r.r.ok :=
  Work.join start.l.l.l.r.r.r.r.r.l.r.r.r.r.l.l.l.r.l.l.r.l.r.r (by decide +kernel) part_lllrrrrrlrrrrlllrllrlrrl part_lllrrrrrlrrrrlllrllrlrrr

theorem part_lllrrrrrlrrrrlllrllrlr : start.l.l.l.r.r.r.r.r.l.r.r.r.r.l.l.l.r.l.l.r.l.r.ok :=
  Work.join start.l.l.l.r.r.r.r.r.l.r.r.r.r.l.l.l.r.l.l.r.l.r (by decide +kernel) part_lllrrrrrlrrrrlllrllrlrl part_lllrrrrrlrrrrlllrllrlrr

theorem part_lllrrrrrlrrrrlllrllrl : start.l.l.l.r.r.r.r.r.l.r.r.r.r.l.l.l.r.l.l.r.l.ok :=
  Work.join start.l.l.l.r.r.r.r.r.l.r.r.r.r.l.l.l.r.l.l.r.l (by decide +kernel) part_lllrrrrrlrrrrlllrllrll part_lllrrrrrlrrrrlllrllrlr

theorem part_lllrrrrrlrrrrlllrllrr : start.l.l.l.r.r.r.r.r.l.r.r.r.r.l.l.l.r.l.l.r.r.ok := by
  apply Work.checked _ 0x1ecd8c766c61d9a63ad8c1ecd8c3d9b181b360eccd1d9687a7619c9cec33906ce703d98ec8f90f66c61ed30366c1d968ecb43ce334dc668367380
  decide +kernel

theorem part_lllrrrrrlrrrrlllrllr : start.l.l.l.r.r.r.r.r.l.r.r.r.r.l.l.l.r.l.l.r.ok :=
  Work.join start.l.l.l.r.r.r.r.r.l.r.r.r.r.l.l.l.r.l.l.r (by decide +kernel) part_lllrrrrrlrrrrlllrllrl part_lllrrrrrlrrrrlllrllrr

theorem part_lllrrrrrlrrrrlllrll : start.l.l.l.r.r.r.r.r.l.r.r.r.r.l.l.l.r.l.l.ok :=
  Work.join start.l.l.l.r.r.r.r.r.l.r.r.r.r.l.l.l.r.l.l (by decide +kernel) part_lllrrrrrlrrrrlllrlll part_lllrrrrrlrrrrlllrllr

theorem part_lllrrrrrlrrrrlllrlrllll : start.l.l.l.r.r.r.r.r.l.r.r.r.r.l.l.l.r.l.r.l.l.l.l.ok := by
  apply Work.checked _ 0x6cda3c365c9ce1b716c86e1b38da6366c359b38d98366d681ab946e63cb434d696cd86d686ce0f2872d9b1ad1b363686cd8d9b0d9b1b3580dad35ad20e5b363670d9c6e0d9b1b361b36366c06d6d26cd6980d9ba5d219cb9370e5a6b4cd698370365b3638d718d9b1ab586cd8d5ac06d5ad2da41ad8b9c6c73361b36366c366c6cd80d6d2e935a66b4c06cf2d0ce5c9ce1b5a5b21b00
  decide +kernel
