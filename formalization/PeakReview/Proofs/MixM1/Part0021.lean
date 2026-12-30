module

public import PeakReview.Proofs.MixM1.Part0020

/-! Mixed root 1, leaves 411813 through 431363 of the proposed subdivision.
The unsigned trace checks both children even if an earlier guard could have closed their parent. -/

@[expose] public section

namespace StatePeaks.Proof.Mesh.Fast.M1

set_option maxHeartbeats 40000000
set_option maxRecDepth 32768

theorem part_llrlrllrllrrrlllllrr : start.l.l.r.l.r.l.l.r.l.l.r.r.r.l.l.l.l.l.r.r.ok := by
  apply Work.checked _ 0x6e4e6d6c733981b73680d9b66d9c1cd8ece380e6d9b1cce600db35b09b1b68b4d1b5cc6b984da36c6b616b52e47340
  decide +kernel

theorem part_llrlrllrllrrrlllllr : start.l.l.r.l.r.l.l.r.l.l.r.r.r.l.l.l.l.l.r.ok :=
  Work.join start.l.l.r.l.r.l.l.r.l.l.r.r.r.l.l.l.l.l.r (by decide +kernel) part_llrlrllrllrrrlllllrl part_llrlrllrllrrrlllllrr

theorem part_llrlrllrllrrrlllll : start.l.l.r.l.r.l.l.r.l.l.r.r.r.l.l.l.l.l.ok :=
  Work.join start.l.l.r.l.r.l.l.r.l.l.r.r.r.l.l.l.l.l (by decide +kernel) part_llrlrllrllrrrllllll part_llrlrllrllrrrlllllr

theorem part_llrlrllrllrrrllllr : start.l.l.r.l.r.l.l.r.l.l.r.r.r.l.l.l.l.r.ok := by
  apply Work.checked _ 0x1f3879c1b4d879c3cc36d86c0de386e71b61ce378c0e738d6c6ce601b3738ed870e7476e0f806d9b98738dcc01ce36366c6ce618d74a35a6cd85ad62c6d4373a1ae636c346b1b398d9ce0da399a733616e0eb626a80dccd98f31c6cd81e9d0dce0e738d9b41bc703c71e70739c6cd8d7303738d9b00d99ad1b336680
  decide +kernel

theorem part_llrlrllrllrrrllll : start.l.l.r.l.r.l.l.r.l.l.r.r.r.l.l.l.l.ok :=
  Work.join start.l.l.r.l.r.l.l.r.l.l.r.r.r.l.l.l.l (by decide +kernel) part_llrlrllrllrrrlllll part_llrlrllrllrrrllllr

theorem part_llrlrllrllrrrlllr : start.l.l.r.l.r.l.l.r.l.l.r.r.r.l.l.l.r.ok := by
  apply Work.checked _ 0x1d9b1b361e70d8da6c0f3879d06dcd836e06f3839cb5a6cd81bc6cda01b34d635b35a26b1b62cd037334e66cc1b38d9b0f386c6dc368359b3340e761bc361ba36db41bc06ccd36c9b1cb30770d69b361d0dc366b45d2c6d436d35b073398e71b383573306db0d69b36186cd8e6730d6b0d5b316e2366b45d2c0d6ac1ce3663ce1c6cd835ac3699a6d6c4d8d85b20
  decide +kernel

theorem part_llrlrllrllrrrlll : start.l.l.r.l.r.l.l.r.l.l.r.r.r.l.l.l.ok :=
  Work.join start.l.l.r.l.r.l.l.r.l.l.r.r.r.l.l.l (by decide +kernel) part_llrlrllrllrrrllll part_llrlrllrllrrrlllr

theorem part_llrlrllrllrrrllr : start.l.l.r.l.r.l.l.r.l.l.r.r.r.l.l.r.ok := by
  apply Work.checked _ 0x1aed1b83f1d0ddc0e6e70f3836731ccd9c06db1b986cd366c03ce1e706f0ed81e70f871b38dc6c39b1b8dc039b9c37383673873371c007663c37703b1dc3c39e1b1b41db0f3c1dc1da3b60d9b60e761e0035e8f0fb03f09f1b86cdc1ec39d8371bb00378c78dc1de1b83c5b368d9d8371b661b370035bd35b83b86ce607d983d35b007b0f0e783f0f06b7873b06cdb07b83b1c37873b00073cc39d83a79b074ec3d1ec1e6368ed8e1ae6073c369ad8077c386f8781cf0de0dd87386e3b07b83c73c0e761d803b38766e0e678e1ad98d9b36000
  decide +kernel

theorem part_llrlrllrllrrrll : start.l.l.r.l.r.l.l.r.l.l.r.r.r.l.l.ok :=
  Work.join start.l.l.r.l.r.l.l.r.l.l.r.r.r.l.l (by decide +kernel) part_llrlrllrllrrrlll part_llrlrllrllrrrllr

theorem part_llrlrllrllrrrlr : start.l.l.r.l.r.l.l.r.l.l.r.r.r.l.r.ok := by
  apply Work.checked _ 0x77386d9d1b38de303759b3406cdce37a30f3871ed0e06d9d1ce3a00
  decide +kernel

theorem part_llrlrllrllrrrl : start.l.l.r.l.r.l.l.r.l.l.r.r.r.l.ok :=
  Work.join start.l.l.r.l.r.l.l.r.l.l.r.r.r.l (by decide +kernel) part_llrlrllrllrrrll part_llrlrllrllrrrlr

theorem part_llrlrllrllrrrrllllllll : start.l.l.r.l.r.l.l.r.l.l.r.r.r.r.l.l.l.l.l.l.l.l.ok := by
  apply Work.checked _ 0x6d8ec36761ccf038d69b361ce8d9d818d5b31d33b1c17535d308f1c738ce61b54d753073636c36761ccec0e741b36398e761b833666cd87638ec76060db36399cc366b4738e681c6d9b1b361b34d9ac0c7599ad35a1aad5a6a0ceb598e846d68e73873b07639c39d80eab5a63aa0f46ce6399ce0e66b4738e681ea43734d68e6c36a6b47341c6d69a9ccd35a1aad96a6a0c0e936d1dd066cf09cb46cd8d9b0f63b03366b1e7418d6cc75b305d3d086d66ce1b516ca3d2a356ce6367383669acd82d69b361b511e5d8e1d174a0639c6e1b8c798e4d6c4763b0e9ad83a746c3a6ad9a38798d06ad568d966b507526ae563656b8b50dd08
  decide +kernel

theorem part_llrlrllrllrrrrlllllllrl : start.l.l.r.l.r.l.l.r.l.l.r.r.r.r.l.l.l.l.l.l.l.r.l.ok := by
  apply Work.checked _ 0x739b839c3c6cd6873c1b70e0db366b073b81cb66c6cd8366c7740dc6d35b079c0369ad86ce36741d9c1e8b61cb4dc738673886cd8d9b0d9d86cf303b4d6c359b340da6cd86e8d9d0771d03a9ad6617a274ec3b1d835ac4dc6e180dd51ab5688
  decide +kernel

theorem part_llrlrllrllrrrrlllllllrr : start.l.l.r.l.r.l.l.r.l.l.r.r.r.r.l.l.l.l.l.l.l.r.r.ok := by
  apply Work.checked _ 0x1e746b4d9b039b39b03cd8ec1acd9c3d36c0766c6cd839b1dc03ce1d6c6ce6076396cd6c07c70d9c6cd874d6c6b603cd8dcc1b38d9d0ed8db0036c761b39c399ce07b1d83b36366c06b635b0d9d1b3b03b35a35ad01ab668d699b4da0b5a9cba613b1d8763b381acd9b0ea1ce8e9d0e9072e71e0ec761b38ec1d366b1b3639a036c7987339c39c7381b66c6cd86cd8d9b00ec7387386b4de1e06d9ac7336686b358d9a6cb406ccd9b435c6b1ce35c0cec761acd9b07663b30ea8035ad31ad2e99726a1b38b4e54e674e85b26ad9a3a8b943572b340
  decide +kernel

theorem part_llrlrllrllrrrrlllllllr : start.l.l.r.l.r.l.l.r.l.l.r.r.r.r.l.l.l.l.l.l.l.r.ok :=
  Work.join start.l.l.r.l.r.l.l.r.l.l.r.r.r.r.l.l.l.l.l.l.l.r (by decide +kernel) part_llrlrllrllrrrrlllllllrl part_llrlrllrllrrrrlllllllrr

theorem part_llrlrllrllrrrrlllllll : start.l.l.r.l.r.l.l.r.l.l.r.r.r.r.l.l.l.l.l.l.l.ok :=
  Work.join start.l.l.r.l.r.l.l.r.l.l.r.r.r.r.l.l.l.l.l.l.l (by decide +kernel) part_llrlrllrllrrrrllllllll part_llrlrllrllrrrrlllllllr

theorem part_llrlrllrllrrrrllllllr : start.l.l.r.l.r.l.l.r.l.l.r.r.r.r.l.l.l.l.l.l.r.ok := by
  apply Work.checked _ 0x6db0f0dcda1ce1b6383b39b0739b075b1b360db1dc0e73686cf00e6d1acd9c1e46ce6c386b4d9b85b21ad8db0d9d1b39c0f368d6b40d9ad1ae36741d9c0e9ad517a274e8e9d0e9366c40f46b548e71ccd1ce38db1c7306d636b0dc761c6b61ab9c5a068e9ad85e26b46b39b0e71b3b0336c6cd84e9d16875ac750bc93968db34d9b0d99b3419d6b47509ea4b9066b4ce785c9ad0e5e54c272bc5a3719a74b50e750b9d4710
  decide +kernel

theorem part_llrlrllrllrrrrllllll : start.l.l.r.l.r.l.l.r.l.l.r.r.r.r.l.l.l.l.l.l.ok :=
  Work.join start.l.l.r.l.r.l.l.r.l.l.r.r.r.r.l.l.l.l.l.l (by decide +kernel) part_llrlrllrllrrrrlllllll part_llrlrllrllrrrrllllllr

theorem part_llrlrllrllrrrrlllllr : start.l.l.r.l.r.l.l.r.l.l.r.r.r.r.l.l.l.l.l.r.ok := by
  apply Work.checked _ 0x6dce1bc70366c6cd61b38e59b5036b635ce06cd8d9b0d9b039c73878f870738e63b1c78c3cdc1e38769b60de0db8701b3a63a46cd8e71cc399ae1cce3c668360ef870fb0e06cd6366cc3b19c6b5a1d8cd359cb406dce1b9c0d9b1b361b8e7406f707c0fb0f603ba359b3076781ec7837740ece6c1e701f1e1b33660f38dc6ce03cc6cd98f63b01db1d8379b400e66d1b38d6c1acb969a356ad0399ce1b3c707636398d9b61c78c3a73b0770e1d67360f38366d8701e3a40
  decide +kernel

theorem part_llrlrllrllrrrrlllll : start.l.l.r.l.r.l.l.r.l.l.r.r.r.r.l.l.l.l.l.ok :=
  Work.join start.l.l.r.l.r.l.l.r.l.l.r.r.r.r.l.l.l.l.l (by decide +kernel) part_llrlrllrllrrrrllllll part_llrlrllrllrrrrlllllr

theorem part_llrlrllrllrrrrllllrl : start.l.l.r.l.r.l.l.r.l.l.r.r.r.r.l.l.l.l.r.l.ok := by
  apply Work.checked _ 0x7f18f38f00fe10f85f1c373b03d8f0d9b1b360766d1ae36700dec781e5cd8d83b4ec366c6cdc003e17f1e0ecd80fcc79e007cbc781e6760eb63cd878079b1ce0ece3b1b03ad37387c06ccd68f36366c3c6cd801e4ece3983b8ce6736073ad39ce1dc003f8c1e1e6d1cec0ece703e1e1d39ad1cd9b01e36c39d83b39b00e674ec781ba3e0ecd81d8e39d0bb4d4d6c6cd0399b4c5cb5b3500eec3e079b4736c06b5b1b66c3b80dd87874da6b61cd9b0075cc78e0f1c74db476c039c66b4766c6cd86d8d9b01d8e39d82d6b4d4d9b1b34000
  decide +kernel

theorem part_llrlrllrllrrrrllllrr : start.l.l.r.l.r.l.l.r.l.l.r.r.r.r.l.l.l.l.r.r.ok := by
  apply Work.checked _ 0x1af279c1e71b3639b03b6366b407c8f6c7079c6b6366c00e99b363e4736366c367603cec1b87a761b38d9d036d8d9ae003ddc077a06f70ec0df38770072ee3c1d9b81cba6d6c3b603761f0771b5a01d9e1b63660e5e780ec731ce1d6c6cd1cd8d9b01ad8f1c3b4da6a01f1c3b8dd03b336d836c73381e2d69cd9b0db3600f63663b1cc1e9e3c06e335b1b6366c39cce6039a7361d366c6cd1b36366c003f31dc7c01ef301d9b0ed839b478ec1d9b06ce70ee03c787706cd8f06b62e9399b473883b8e6d0766c1cec3e0ed8e6b40e9b1e36c1d9b01e38ecec0dc7879b035cc78e1d69ad3506ce62e71d000
  decide +kernel

theorem part_llrlrllrllrrrrllllr : start.l.l.r.l.r.l.l.r.l.l.r.r.r.r.l.l.l.l.r.ok :=
  Work.join start.l.l.r.l.r.l.l.r.l.l.r.r.r.r.l.l.l.l.r (by decide +kernel) part_llrlrllrllrrrrllllrl part_llrlrllrllrrrrllllrr

theorem part_llrlrllrllrrrrllll : start.l.l.r.l.r.l.l.r.l.l.r.r.r.r.l.l.l.l.ok :=
  Work.join start.l.l.r.l.r.l.l.r.l.l.r.r.r.r.l.l.l.l (by decide +kernel) part_llrlrllrllrrrrlllll part_llrlrllrllrrrrllllr

theorem part_llrlrllrllrrrrlllrlllll : start.l.l.r.l.r.l.l.r.l.l.r.r.r.r.l.l.l.r.l.l.l.l.l.ok := by
  apply Work.checked _ 0x1e4e9d8f074d9b1d3980f19ce33986d9b1b361b36366c03b319d9b1ccd86ad9a06ce3669b60ce9b33668ea03b8d8d69cec3e01e636a763b075399cc738ec700736b478e6370e6c6c0ece19d9b1ccd86ccd9b00365b361e8738dc370ecd831acd9b0cd5b1d68475a6cd836674753d40e9c6ce3a307669a6cd8d83b543c5b547323972752c73636369c343b33875987669a6cd8d83d50759b1ad839726ad58e80355e8b4d1aae9698752b33669b361b517529d2b0ea0
  decide +kernel

theorem part_llrlrllrllrrrrlllrllllr : start.l.l.r.l.r.l.l.r.l.l.r.r.r.r.l.l.l.r.l.l.l.l.r.ok := by
  apply Work.checked _ 0x1e58ecd8d9b8f00f35a1cf1ce6370db1b00f2c79e2e40f1d687c3cd8e6369b01d8ece358d9b1b4078f2790f1d99ac03a6b45e89ac6b4d9b0b5b272e61396875a4b9353acc5d5b31c272d06cd8d8d99b0b56cd1d44d5b31c5ca399cc69b36363669b09b3635a2d5b4c7510e565b32e53540
  decide +kernel

theorem part_llrlrllrllrrrrlllrllll : start.l.l.r.l.r.l.l.r.l.l.r.r.r.r.l.l.l.r.l.l.l.l.ok :=
  Work.join start.l.l.r.l.r.l.l.r.l.l.r.r.r.r.l.l.l.r.l.l.l.l (by decide +kernel) part_llrlrllrllrrrrlllrlllll part_llrlrllrllrrrrlllrllllr

theorem part_llrlrllrllrrrrlllrlllrl : start.l.l.r.l.r.l.l.r.l.l.r.r.r.r.l.l.l.r.l.l.l.r.l.ok := by
  apply Work.checked _ 0x74ece639cc0f3875b1b3603b3639cc39c761ce3d01e4d9b1b361b6c6d803bc3c1e4ecd8e7301dc786f0e60ece6367383b1e61bc3d800f33b0e71c35a6cd8e70d9d8072dc7839c761ce3b074d9b1b38e601ae63d1cce6c3b1cf0399b4763980e731ce1cf0de06d9b1b3661b35366b401e761c6b3c43ce3cc39e1b8356c6cd8e70d9d9803b5a39c787638f01e2d98e751ce3c6c3cc78f0399b476639800d5b31d33b1c174d7309e8b46cd366c3b1d61d8ed03359b31d8e3b1d8135a9cba61735a21b2e4d4da6b61b85b28e65ba26b46b63730d6c6cd82e9d86e841ae4f542e9935a3ad19d68e8765a66cb64d681733a98eab9698274f42e4374716a74a9b4d6c370b664d56d3475175280
  decide +kernel

theorem part_llrlrllrllrrrrlllrlllrr : start.l.l.r.l.r.l.l.r.l.l.r.r.r.r.l.l.l.r.l.l.l.r.r.ok := by
  apply Work.checked _ 0x7718f8f0e666e3980fa0f3c38d99af10763d8e71f0738f007c8ec0d9b1b1b4da39b419e335ac3b361d861ab668d669ae3582ec76174ecc21ab6399cc2daa6ba613b1c6d8e1d2763b0e9b6086cb998cd6b4d99a1d8b56ad0366c6c6e35c39c6e06770e368db361d9b060d99b3619b4cda6c3b1c738272e4d5b34750f31e1cd8e1c81ce39c3b4d8d833a99da3a1e5a66b935a04d6c75a174f42366c76471d8ec39c3cd368e60c6cd8ea33a6731d96c10db1b61d385d36a389b3636356c2d5b34711d8ba8d4d6cd1b617388d96c9a6cd8d8d5b080
  decide +kernel

theorem part_llrlrllrllrrrrlllrlllr : start.l.l.r.l.r.l.l.r.l.l.r.r.r.r.l.l.l.r.l.l.l.r.ok :=
  Work.join start.l.l.r.l.r.l.l.r.l.l.r.r.r.r.l.l.l.r.l.l.l.r (by decide +kernel) part_llrlrllrllrrrrlllrlllrl part_llrlrllrllrrrrlllrlllrr

theorem part_llrlrllrllrrrrlllrlll : start.l.l.r.l.r.l.l.r.l.l.r.r.r.r.l.l.l.r.l.l.l.ok :=
  Work.join start.l.l.r.l.r.l.l.r.l.l.r.r.r.r.l.l.l.r.l.l.l (by decide +kernel) part_llrlrllrllrrrrlllrllll part_llrlrllrllrrrrlllrlllr

theorem part_llrlrllrllrrrrlllrllrl : start.l.l.r.l.r.l.l.r.l.l.r.r.r.r.l.l.l.r.l.l.r.l.ok := by
  apply Work.checked _ 0x1f1371b1d9b1b6035cd8d87b1d83b34d9b00e669b66c6cd86ad9a06b666c2ead9a380ecd8de3c07939e386d9b1ce601d39b63c36c7039c69b66c6cd86ccd9b003a99ad399b09d99b31ab660d726ad98c1b5a2d69ad84d5b49d8e398878d6cc63cce6366c1d99b361ab6680e6b366c31d9b1ad0d5ad480d5ad31ad51aab56cd1d1729a8e83c786ccd9879ad1ad606d36c36746cf03b21cea2d3a75279886b66730db36366c3669b3603b1e1b38d9c1da6b61ab6680d6d336174d5b309b666cd1d43c9d481aada68e99d8e0b5c9ea13d168d9b4731ce39c19d33b1d0eccd9b40c6b4d6c2e9c43c71b85b8e26cd366c36a2da9472ea8e53a716c8db1c6d3866cd366c36881d2e90
  decide +kernel

theorem part_llrlrllrllrrrrlllrllrrl : start.l.l.r.l.r.l.l.r.l.l.r.r.r.r.l.l.l.r.l.l.r.r.l.ok := by
  apply Work.checked _ 0x1dc6cd6c0dcdc0f63c1b358f3b01d69cd836c7603b8769b360770ecd681e4d9b1b361db1b603b63b06b3670f4ec00ec71b3639cc1ba39d83ad35b01b636c3671b360ed8db01b3636730e9b363b03ad366c3a83a6b6616e39d0e41b71e0e6761b8ec1d9b1b33603b1e1b3639cc1e9d83ad8d9b00e7386e1cf0dc1b66c6cd86cd366b01b33668d71a9b8d60ba71ad68763cc38035a6735a2e4d61ad355cac1aae5a636aa0
  decide +kernel

theorem part_llrlrllrllrrrrlllrllrrr : start.l.l.r.l.r.l.l.r.l.l.r.r.r.r.l.l.l.r.l.l.r.r.r.ok := by
  apply Work.checked _ 0x1bb636c0ee1da6b603cd8db0d9d873381b66c6cd874ec3b1d803b8c6eb637301f1c733983b363730dc761ccf003b3b0e9c39b3398dc0771c36761b3b0766c733601ae4db398e738366c73603731b86e361b66c6cd86ccd9b00799c6f0d83ccec39c70d69b38e639c03cdc7873381ae4f473398e738366d1cd800f45a6e3742e646b4dd1c5ca1ad93596b4d0ba6b644ec78763b30726e3708e9ae45e89b63b0da6d82e761c41d38b935399d8e1d56b4d05ae63d509cb436569a74da38b94d6cc5680
  decide +kernel

theorem part_llrlrllrllrrrrlllrllrr : start.l.l.r.l.r.l.l.r.l.l.r.r.r.r.l.l.l.r.l.l.r.r.ok :=
  Work.join start.l.l.r.l.r.l.l.r.l.l.r.r.r.r.l.l.l.r.l.l.r.r (by decide +kernel) part_llrlrllrllrrrrlllrllrrl part_llrlrllrllrrrrlllrllrrr

theorem part_llrlrllrllrrrrlllrllr : start.l.l.r.l.r.l.l.r.l.l.r.r.r.r.l.l.l.r.l.l.r.ok :=
  Work.join start.l.l.r.l.r.l.l.r.l.l.r.r.r.r.l.l.l.r.l.l.r (by decide +kernel) part_llrlrllrllrrrrlllrllrl part_llrlrllrllrrrrlllrllrr

theorem part_llrlrllrllrrrrlllrll : start.l.l.r.l.r.l.l.r.l.l.r.r.r.r.l.l.l.r.l.l.ok :=
  Work.join start.l.l.r.l.r.l.l.r.l.l.r.r.r.r.l.l.l.r.l.l (by decide +kernel) part_llrlrllrllrrrrlllrlll part_llrlrllrllrrrrlllrllr

theorem part_llrlrllrllrrrrlllrlrl : start.l.l.r.l.r.l.l.r.l.l.r.r.r.r.l.l.l.r.l.r.l.ok := by
  apply Work.checked _ 0x7e383d0f1c763b1c1ec38ecc6e06b66c6cd83b1da6b40d9ad8d6c1bc0dab6685e31e8b60ece1b370eb635b01b35b1ad839dc07668bb4783acd985b00f8fa781db80fc70de7006cd9b0e6738d83ce1c6d86b4ec5c86e9b438d6c396d46b6c8037ce0eb39c6c83d1d6079e0cf3361c3b17a26c3a679c3874bae61383669b361b8d866ad98e99e38274d68bd11b36366c38d9b1b361e3c370635a6cd85ad935cc21b3636366c7301dc3e0f667360799b33660799b1cd83b1b33663d8e01ed8e0eb666cc0f38d91d99cc74e600ecd86770c6b361d66c33ce18d69b07368b9358d6b1d33b1c17d09e8b4366b1b3600
  decide +kernel

theorem part_llrlrllrllrrrrlllrlrr : start.l.l.r.l.r.l.l.r.l.l.r.r.r.r.l.l.l.r.l.r.r.ok := by
  apply Work.checked _ 0x1f4ee03dce03c71d38f187c38dba1d8e06e366b60f18e6e18d69ae4366cd8d9b0763b506e369ad838735b22d8e5b500ef870dec3e01b3668e66cd0f19d1b586db0e3b18d678b403b1e1f3636c0eb59b303ce31b59cc7603e707cd8db01e668ece3a01e6c336c6359b0ece19d9b0c72d360f45a69ad4d730b9b44d686cd366c07d8783cf603b8d9ac1e6c1e639b1dc0ecec1bc0766ccd983b8d9ac0e9b33663cc1f1c39b1dd003c5c746dc33635b06ad698d6b00
  decide +kernel

theorem part_llrlrllrllrrrrlllrlr : start.l.l.r.l.r.l.l.r.l.l.r.r.r.r.l.l.l.r.l.r.ok :=
  Work.join start.l.l.r.l.r.l.l.r.l.l.r.r.r.r.l.l.l.r.l.r (by decide +kernel) part_llrlrllrllrrrrlllrlrl part_llrlrllrllrrrrlllrlrr

theorem part_llrlrllrllrrrrlllrl : start.l.l.r.l.r.l.l.r.l.l.r.r.r.r.l.l.l.r.l.ok :=
  Work.join start.l.l.r.l.r.l.l.r.l.l.r.r.r.r.l.l.l.r.l (by decide +kernel) part_llrlrllrllrrrrlllrll part_llrlrllrllrrrrlllrlr

theorem part_llrlrllrllrrrrlllrr : start.l.l.r.l.r.l.l.r.l.l.r.r.r.r.l.l.l.r.r.ok := by
  apply Work.checked _ 0x7e5b8f00f90fb0e1f91e4e1f03be383cce61d9e1b380f3361e673073d8e0d979ac6d9b003799c1e673360e73d8e000efa3c98c0
  decide +kernel

theorem part_llrlrllrllrrrrlllr : start.l.l.r.l.r.l.l.r.l.l.r.r.r.r.l.l.l.r.ok :=
  Work.join start.l.l.r.l.r.l.l.r.l.l.r.r.r.r.l.l.l.r (by decide +kernel) part_llrlrllrllrrrrlllrl part_llrlrllrllrrrrlllrr

theorem part_llrlrllrllrrrrlll : start.l.l.r.l.r.l.l.r.l.l.r.r.r.r.l.l.l.ok :=
  Work.join start.l.l.r.l.r.l.l.r.l.l.r.r.r.r.l.l.l (by decide +kernel) part_llrlrllrllrrrrllll part_llrlrllrllrrrrlllr

theorem part_llrlrllrllrrrrllrlll : start.l.l.r.l.r.l.l.r.l.l.r.r.r.r.l.l.r.l.l.l.ok := by
  apply Work.checked _ 0x1e66ce1b367035b670d8773a1b9c06cce9d0d9c799380ece635ce06d9b0f9360d9d1b380f1e1b86ec760db360f26b6366c36746cec07b1d8366b46b8d9d00dd8f381b6c76076731b9c0e5b339c366c76380eb635cc1dc3c36746ccec007b1d83ce0de1b879c3ce8366c761b8ec06d9c363d386b635b0d9c6ce81ec760e6d1dc0079c3b0e639c6cd873870f38761cc738d9b0d9c39835b1b39c1d3c17a326cd8e71bb0366c79c0b56b472e987d046adc65a8d5d3b0d8b6503666b46cd35686cb4e65b23a75600
  decide +kernel

theorem part_llrlrllrllrrrrllrllr : start.l.l.r.l.r.l.l.r.l.l.r.r.r.r.l.l.r.l.l.r.ok := by
  apply Work.checked _ 0x1bcc77386e700d9b1b3986ccea3666b4e036e636cd81b36366c3666ce80e66e70d8e6e39b0739b0374e86e706e746cd9b03ce1b39b00763b839c6e399c1b3639d1b38e70078cd399c63738761cc6e366c398c3d1969ad8d6c3a62d91cdaa0d59b33586ad968d80
  decide +kernel

theorem part_llrlrllrllrrrrllrll : start.l.l.r.l.r.l.l.r.l.l.r.r.r.r.l.l.r.l.l.ok :=
  Work.join start.l.l.r.l.r.l.l.r.l.l.r.r.r.r.l.l.r.l.l (by decide +kernel) part_llrlrllrllrrrrllrlll part_llrlrllrllrrrrllrllr

theorem part_llrlrllrllrrrrllrlr : start.l.l.r.l.r.l.l.r.l.l.r.r.r.r.l.l.r.l.r.ok := by
  apply Work.checked _ 0x7b1d0f4e83b8738d9cc6ce6076396d35a03d3879c1d8ec366b986cdcc0e72da6b600
  decide +kernel

theorem part_llrlrllrllrrrrllrl : start.l.l.r.l.r.l.l.r.l.l.r.r.r.r.l.l.r.l.ok :=
  Work.join start.l.l.r.l.r.l.l.r.l.l.r.r.r.r.l.l.r.l (by decide +kernel) part_llrlrllrllrrrrllrll part_llrlrllrllrrrrllrlr

theorem part_llrlrllrllrrrrllrrllll : start.l.l.r.l.r.l.l.r.l.l.r.r.r.r.l.l.r.r.l.l.l.l.ok := by
  apply Work.checked _ 0x7d8f07b1d80f97380e5b8e8e7074ec3671b3a0766c739c1ce3b0e71d80f31b36366c399d8738ec01b718e5b3a3740f38cdd8730766e1b9c1e38ec39e1d800db636c1b3b079c38756cc2db23c5b41b6c760d9e703ce86e0db1ad86cec367981dc6d075a8b681d356b30bd139c5d3a26ad90e9d169d8ec3a6d0b9d1c4359b34738e98e6738174e38f31d8474d99b342d974e886ab5a63a99d68e0ba6ba984d6c6d9b06cd8e66cd81d2763cc39b5080
  decide +kernel

theorem part_llrlrllrllrrrrllrrlllr : start.l.l.r.l.r.l.l.r.l.l.r.r.r.r.l.l.r.r.l.l.l.r.ok := by
  apply Work.checked _ 0x6f279b18eec3818db6386cd63d8ec06d6c6d839c7a7601b3636399e3b07376036cd8d9b0d9a6cd60366c6cd86cec3676701da6d1ab5a01d359ad87b1d80dd8e1cd8f63b00e5b3876c6d83b36366c06cd8d8d9d9c1cde03b635b0d9a6cd801cce7839c3b1d8798763b036cd8d9ac3669acd680d99b3686b8d635c6b8174e8d6b0ec79843699b1ce36371b816ab5a63a99da3826e63b0d9b1b60d5b31c36c6d9b06d35b341c83719b386d9b346ce61b4e5c8d9b406cd8d8e786e1b8dc0bb1c6d35a1d9b0ed60d701b2d9b0cda6d1b61d8ec39c18ec5cce399b50762d5ad341ad9b0ec356b0e66cd86d87400
  decide +kernel

theorem part_llrlrllrllrrrrllrrlll : start.l.l.r.l.r.l.l.r.l.l.r.r.r.r.l.l.r.r.l.l.l.ok :=
  Work.join start.l.l.r.l.r.l.l.r.l.l.r.r.r.r.l.l.r.r.l.l.l (by decide +kernel) part_llrlrllrllrrrrllrrllll part_llrlrllrllrrrrllrrlllr

theorem part_llrlrllrllrrrrllrrllr : start.l.l.r.l.r.l.l.r.l.l.r.r.r.r.l.l.r.r.l.l.r.ok := by
  apply Work.checked _ 0x1d8ec36e706db0366f3837603c9d3a371b06e9c399ce06b71c3a71b3b0d9d80dd873b0799ac6b981ec743acdb006f30dd0ecf30d9d83b63b01adc70dd86e87b1d800ec71ec361b3d870793998f270e5b38db072d99b079c6ce0f38e700dd1b1b6c760d6ce0f31e741e71cc00
  decide +kernel

theorem part_llrlrllrllrrrrllrrll : start.l.l.r.l.r.l.l.r.l.l.r.r.r.r.l.l.r.r.l.l.ok :=
  Work.join start.l.l.r.l.r.l.l.r.l.l.r.r.r.r.l.l.r.r.l.l (by decide +kernel) part_llrlrllrllrrrrllrrlll part_llrlrllrllrrrrllrrllr

theorem part_llrlrllrllrrrrllrrlrll : start.l.l.r.l.r.l.l.r.l.l.r.r.r.r.l.l.r.r.l.r.l.l.ok := by
  apply Work.checked _ 0x7ce1e703e70f380dacd61bc1f135b1b361b3a36740f63b06cda371b3806d66d836b3660ecd8d9b0d9d86cf1c07b1c35a6cd86ce8d9d800e6e1b1e31b39b0cd686da6d837836e1c369ad86e36741c6b606b4d968d5b2b0e9ad45e89b2d93587a2d39d1b17280
  decide +kernel

theorem part_llrlrllrllrrrrllrrlrlr : start.l.l.r.l.r.l.l.r.l.l.r.r.r.r.l.l.r.r.l.r.l.r.ok := by
  apply Work.checked _ 0x1f60bce1b59b6076c71b39c37036b6366c36761b39c01e70f27661e731b83b38ec3670036b635b06cd8ee81b366b60e781ad8d9b0d9c6ce83b48e6b46b3670706d6c6b60d66b1ec76036b635b0738f3b00d9b1b361b3b0d9ce075a6cd86ad9a06cd8d9b0d9d1b3b03b68e01b36366c3a761d8ec0ed48e9ad45ae43a6b917a274ec3742dc64366c73398738ec3c71d81d9a6cd86b6606cd8d9b0ed8db03ad9886ab69a3a6763a0b5a9ae984db1b66c1b635b341a74ec37080
  decide +kernel

theorem part_llrlrllrllrrrrllrrlrl : start.l.l.r.l.r.l.l.r.l.l.r.r.r.r.l.l.r.r.l.r.l.ok :=
  Work.join start.l.l.r.l.r.l.l.r.l.l.r.r.r.r.l.l.r.r.l.r.l (by decide +kernel) part_llrlrllrllrrrrllrrlrll part_llrlrllrllrrrrllrrlrlr
