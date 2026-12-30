module

public import PeakReview.Proofs.MixZ23.Part0023

/-! Mixed root zero, proposed leaf ranks 21612845 through 21634586. Every instruction is checked by kernel reduction. -/

@[expose] public section

namespace StatePeaks.Proof.Mesh.Fast.M0

set_option maxHeartbeats 40000000
set_option maxRecDepth 32768

theorem part_llrrllrrrrrrlllrl : start.l.l.r.r.l.l.r.r.r.r.r.r.l.l.l.r.l.ok := by
  apply Work.checked _ 0x6ce33a7435a6d1cb926b535a0d66cd8e4d69d0371b1b8d865b3639b1b60ce5c91b36366c366b51cda0d8d4e69b356366b06b86e36371b0c1ce392b671b3616c8db1b8738dc19a6e36366c6d8393671ce180
  decide +kernel

theorem part_llrrllrrrrrrlllrrl : start.l.l.r.r.l.l.r.r.r.r.r.r.l.l.l.r.r.l.ok := by
  apply Work.checked _ 0x1ab5368e5cc71ad383569ab61acd5b074da39d03674728d9b1cce1b335b0d99ae06cd635b0d66b1b3361ad6359ac06d368d9c6ce0d9b1cd873a39d00da66ad4da1acd8d9c6c359ac6ce360d731ad61b4d7301ae639d1ba18733366c730d99b31b33661b336359c3669cd1b3639c0369c6d3686cd68d9ac369b474d6803a5b31d2e61aad64da5acc1ce39c1b3568e6c39c6e072a6cd8d9c35a66cd835cc6b986d635cc0d6c6cd1ad35ac366b40d9b47368738dc1b6370dc701d3398e5b0f266ce1d339c0d738356b1acd4d686ad3566b41b4da3a6d039c6e19e38c3666ce1b3636706cd35ce1ad81acd98d9b30d66b46cd36686b6359ad01b368d69ad0e6738366c6cd874da8e7400
  decide +kernel

theorem part_llrrllrrrrrrlllrrrl : start.l.l.r.r.l.l.r.r.r.r.r.r.l.l.l.r.r.r.l.ok := by
  apply Work.checked _ 0x6ccd99cb91b8e367306ad72371c733903666cd8e6c0d9c73a8f5072e436c9b691b4db21acd686cd6366b0d66b31acd583671b6360359bb0f60d9b0f1e1ce8374786ce61ee0f6c0dc6d806b4d68d5c72e4e86acd69b01b3635b272e98764d6d8836c6e1ce8dc076936e236b49d690d6b0d99b386ccd9c1ad36366c6c35a6c6cd35a06d368d9b1b3600
  decide +kernel

theorem part_llrrllrrrrrrlllrrrr : start.l.l.r.r.l.l.r.r.r.r.r.r.l.l.l.r.r.r.r.ok := by
  apply Work.checked _ 0x1b36371e1b361e3b0e706ce35a371e1b36035a6d1acd698d9ab036c6c7535c8ea7641b8d8dc780f2791b64ec86b61b3366366cc3599b361ab359b0369b1b3639b00d9b1ce39c399ce0f1e1ce1ce39d01ae935c8d69d1b358da1ad38e66c9b406cd8d8e5cc6e31cb98e5d30366ad46cda1d356b0e6ad40793a3c9b90e63671b8e1b38dc706cd8d9c359b1ce3606b4d68d9ac6cd600
  decide +kernel

theorem part_llrrllrrrrrrlllrrr : start.l.l.r.r.l.l.r.r.r.r.r.r.l.l.l.r.r.r.ok :=
  Work.join start.l.l.r.r.l.l.r.r.r.r.r.r.l.l.l.r.r.r (by decide +kernel) part_llrrllrrrrrrlllrrrl part_llrrllrrrrrrlllrrrr

theorem part_llrrllrrrrrrlllrr : start.l.l.r.r.l.l.r.r.r.r.r.r.l.l.l.r.r.ok :=
  Work.join start.l.l.r.r.l.l.r.r.r.r.r.r.l.l.l.r.r (by decide +kernel) part_llrrllrrrrrrlllrrl part_llrrllrrrrrrlllrrr

theorem part_llrrllrrrrrrlllr : start.l.l.r.r.l.l.r.r.r.r.r.r.l.l.l.r.ok :=
  Work.join start.l.l.r.r.l.l.r.r.r.r.r.r.l.l.l.r (by decide +kernel) part_llrrllrrrrrrlllrl part_llrrllrrrrrrlllrr

theorem part_llrrllrrrrrrlll : start.l.l.r.r.l.l.r.r.r.r.r.r.l.l.l.ok :=
  Work.join start.l.l.r.r.l.l.r.r.r.r.r.r.l.l.l (by decide +kernel) part_llrrllrrrrrrllll part_llrrllrrrrrrlllr

theorem part_llrrllrrrrrrllrll : start.l.l.r.r.l.l.r.r.r.r.r.r.l.l.r.l.l.ok := by
  apply Work.checked _ 0x1ad99b31b33661b4d8396cd8d9b0d6c6cd836731b3980d7274b5a6b47360366cc7874ce4d699d4c1b4da1b366c36c359b1ce386cd358d9b1b0399cc733981ab5a6b986b4e5a1b80d99d98d1cd9d06b58eb1b0d6cd681b4da399d31ae6075b1d1ad8e86ce8e5b1d0369d0eccd6366c6b0d9ac6cd8d681cce70e74c0d6d61763399cc73398369b00d69b3361ad86b58e1b36359b0d9b0d9c731b38e61acd681d69ad1c721ad35a38e4d9b1b361ad86b4e66c35ac0eb58b06ce36635a71ad38359b3435a6b46b58359ac6b4d9a1b39c1b38d9c3666ce0d9a6ccd80da56b4d9b0db0d9ad1c0e669b38d986cd61b35a361acd8d9a6b0d9b0e66c6ce3986b4d9a06d69ad1b1b480
  decide +kernel

theorem part_llrrllrrrrrrllrlr : start.l.l.r.r.l.l.r.r.r.r.r.r.l.l.r.l.r.ok := by
  apply Work.checked _ 0x7ce3639c70e71ce1ce3700f69b1ae4da03b474e8dc3572e41d9b0d6c6b61b361b36359ac03d99b1cce635a07b3635681ba750f1ad8da366e0d9a6cd803d9ce1ce39c1b363c701ee4e718e5b2076730d6d2f135a66b6303b361e2d9a6cd1b36399a01f339c396c3b1d874e80f1cb8e6793a03e666b1ccce6075a366c6d86b363669ac00e9acd9a26ce707393b358875ac4d9b0ddb106cd6366c6b361b4371b0d6c5ad35a2735a6cd870369ad366c387339d074b6b13acd6880
  decide +kernel

theorem part_llrrllrrrrrrllrl : start.l.l.r.r.l.l.r.r.r.r.r.r.l.l.r.l.ok :=
  Work.join start.l.l.r.r.l.l.r.r.r.r.r.r.l.l.r.l (by decide +kernel) part_llrrllrrrrrrllrll part_llrrllrrrrrrllrlr

theorem part_llrrllrrrrrrllrr : start.l.l.r.r.l.l.r.r.r.r.r.r.l.l.r.r.ok := by
  apply Work.checked _ 0x7c3f1726f0cf103e339c3d17c306b98da3a9ab9473a81a3e9d89e41eae9079c5ce39c0d9c6cd86cd8770adc67239c69b8e38dc660e56cb475a32d6c66d203b1d3a3903e574c1ece35e30d9b1b8079789ae436e3837a81f48f8ce70e5cc1ad8d8d69792d93a1ad72603f266e8e07340db4d5ad11ce3a5ca375478626e53c8db49ae4e9730eb26b590d9b0686d2ea4d6c5b2d3a7471b8c3683747a1729ca356d69cb4706e4e4f49b8c38ea9ae591baa873820f56b461e5272e4b7139c6d8dc1686cd749b98335d69cba4386e70a1e5354f38dc393236b4e9748ea39176b4539540
  decide +kernel

theorem part_llrrllrrrrrrllr : start.l.l.r.r.l.l.r.r.r.r.r.r.l.l.r.ok :=
  Work.join start.l.l.r.r.l.l.r.r.r.r.r.r.l.l.r (by decide +kernel) part_llrrllrrrrrrllrl part_llrrllrrrrrrllrr

theorem part_llrrllrrrrrrll : start.l.l.r.r.l.l.r.r.r.r.r.r.l.l.ok :=
  Work.join start.l.l.r.r.l.l.r.r.r.r.r.r.l.l (by decide +kernel) part_llrrllrrrrrrlll part_llrrllrrrrrrllr

theorem part_llrrllrrrrrrlrll : start.l.l.r.r.l.l.r.r.r.r.r.r.l.r.l.l.ok := by
  apply Work.checked _ 0x78cd9c6b4d686b5a6b40cd6d359ad0d69d1ad681b8e3323ab9721c766c6cd8369b41d476a3366b4d9b06d69ad0383cb917272b5b16b35a22ed2dac443a5d8a752ec90
  decide +kernel

theorem part_llrrllrrrrrrlrlr : start.l.l.r.r.l.l.r.r.r.r.r.r.l.r.l.r.ok := by
  apply Work.checked _ 0x1b38d672b61cd5a0ece0ce9b474da19b6370e6c6e0f20d9b1cad68d9b1ad0e56b46ccd681b38e6c6d81b38f470e586d3b2369b4359d0d9b1b361b358d9ac1cb66c03b8e169d3b0e742e5e3846ccd5a6ad687356b03b8e0d4db1b47636c19cd8dc366c7360f2039b47a1c9e3896cd6366c36c6b986d368369b1cd8dc0e71e19ca1ad35a369ae4399b839b1cd86e3833666cc6ccd986b63635b1ae606b4d9a359ab61b35a073639b0e70dc6c738078aad9b1cd874da39d06ce367063a9ad474ea1cc6e3896b366359b30da9ad86d36a0db1b61cd8db039c7869ca035b92c74acd9c56cd8e6c2e507535b92c0
  decide +kernel

theorem part_llrrllrrrrrrlrl : start.l.l.r.r.l.l.r.r.r.r.r.r.l.r.l.ok :=
  Work.join start.l.l.r.r.l.l.r.r.r.r.r.r.l.r.l (by decide +kernel) part_llrrllrrrrrrlrll part_llrrllrrrrrrlrlr

theorem part_llrrllrrrrrrlrrll : start.l.l.r.r.l.l.r.r.r.r.r.r.l.r.r.l.l.ok := by
  apply Work.checked _ 0x6ccd69c366b38366c6ccd61cb939720d69acd86d686cd8e6c3671b386ce36700d9b19ccd98d9cc359ad1b035a676346b4cd69d06b35a36c6d30d6c6b35a06d368e66b4d1cce606ccd63599b30d5a6b350d96cc6ccd91b334d9c68da66c6ce340dab4d5a8db00d66ce1cd61b363666b072e4d721b5a38e71ce0d66ce1cd981b4da36a2d9b31b61ad366874c1accd69d0d9ad383666cc6cd8d661cb9365b3035a6b3586d6c1acd8d66b0d9b1ad361b36366c0369b4752733670d9b30d69b361ad35a00
  decide +kernel

theorem part_llrrllrrrrrrlrrlr : start.l.l.r.r.l.l.r.r.r.r.r.r.l.r.r.l.r.ok := by
  apply Work.checked _ 0x1d3b358d9ac3671b3580f4f43c0eb363966b07972733981e69ad0ecd639ac03e71b38738d9c1b3668e71b3807d368e9d01e66e30e5cb93599c83ace5a1b63359b1ad35803ae70e19d9a7386cd8d8399b31e60eb935a1cd6c3c07b36366ce0d9b03d74740f38e39c6e075a66b4c6ccd6981e5a72d0eb4d9a359ad003671b36366c3706e1b362d69ad13b39b086b63669b361c371c36c5ad689d9ac41b5359ac6b35a1c34d69b3616b34d66b0db079c7384359d1acd8d69ac36706cd86cd68b5a6b3470ecd8d9b0d00
  decide +kernel

theorem part_llrrllrrrrrrlrrl : start.l.l.r.r.l.l.r.r.r.r.r.r.l.r.r.l.ok :=
  Work.join start.l.l.r.r.l.l.r.r.r.r.r.r.l.r.r.l (by decide +kernel) part_llrrllrrrrrrlrrll part_llrrllrrrrrrlrrlr

theorem part_llrrllrrrrrrlrrr : start.l.l.r.r.l.l.r.r.r.r.r.r.l.r.r.r.ok := by
  apply Work.checked _ 0x6f2e4e9c83a9d9d1b3a1ad8d9d00d795d30f03dcb41ee3a3718d9d1ce3a01e5e2790e5e23983e31dce1878cf4e35a706b4e81f4e4dc0f66c6cda1b360367723ab5a00d66b45b9689ad366c2d99b2738e399c1b607946d62e4d6b16b4d99c8e0f1546ccd98e71c738e0db0eb17949ad335b11b5a0d66b1cb6396c16ce363671e0d9a6b46cd8d68359b340dad35a2dcb44359b33871caeac5d2386ccd66c2e71c6e31acd8dc369b1e06cd6076b45c80e5ad368d5cb446735c9ae90ced5a246ce2d69b472d365c86c3a3666ba4d74c3969cba470740
  decide +kernel

theorem part_llrrllrrrrrrlrr : start.l.l.r.r.l.l.r.r.r.r.r.r.l.r.r.ok :=
  Work.join start.l.l.r.r.l.l.r.r.r.r.r.r.l.r.r (by decide +kernel) part_llrrllrrrrrrlrrl part_llrrllrrrrrrlrrr

theorem part_llrrllrrrrrrlr : start.l.l.r.r.l.l.r.r.r.r.r.r.l.r.ok :=
  Work.join start.l.l.r.r.l.l.r.r.r.r.r.r.l.r (by decide +kernel) part_llrrllrrrrrrlrl part_llrrllrrrrrrlrr

theorem part_llrrllrrrrrrl : start.l.l.r.r.l.l.r.r.r.r.r.r.l.ok :=
  Work.join start.l.l.r.r.l.l.r.r.r.r.r.r.l (by decide +kernel) part_llrrllrrrrrrll part_llrrllrrrrrrlr

theorem part_llrrllrrrrrrrlll : start.l.l.r.r.l.l.r.r.r.r.r.r.r.l.l.l.ok := by
  apply Work.checked _ 0x1d2b2d66b46b35a1b3986d36371b813a5b8f0c5accd6c7383a366c6cd873639b0350d78e46b35a39ac39c738366c7382738ce52d6c6b61ad35b07339c1cd8db0e71ce0683b29db11d93b36283a9aae5c94753b286ea8e0
  decide +kernel

theorem part_llrrllrrrrrrrllrl : start.l.l.r.r.l.l.r.r.r.r.r.r.r.l.l.r.l.ok := by
  apply Work.checked _ 0x1ad35a397384d66b435d26b46d3636c6e09ad8369b1c9ad35a1ad35a3671b384d59ad40d9ac6cd86b4d5b0d9ad06c72a6e359ac6cd60cd9b1b8d861ace359c35a6b360d5ac6b61ab58d5ac0d6c6e360e71b8663ce1b2d93666cc19ad3668e6c7360c1cd8db0e6d1ce0cd3a6cd8d9b06e1b363670c359acd86cd686ad4d5ac35a6ad60738e706e38c9ce3c3666ce1acd670339b1b61cd8dc180
  decide +kernel

theorem part_llrrllrrrrrrrllrrl : start.l.l.r.r.l.l.r.r.r.r.r.r.r.l.l.r.r.l.ok := by
  apply Work.checked _ 0x1b36366c369ac6cd83666d360e71b384d97272d3646ad99a1ad8d6366c6b60d9cc0d9b1ac6ccd68d9b074e3a741ab671c8d669b363580d99b4da1ad8d9b0d5a6cd835a6b46d35c81ad8dc711ab671c8d726cd61b363670d66c73360399b4d86cda366c39c73a01b35a399cc369b361b8d9a0da6c6b535a0dc6d1b8dc18d69c9cb4d686ad9c686cd8d6c369b1b360e674e00
  decide +kernel

theorem part_llrrllrrrrrrrllrrr : start.l.l.r.r.l.l.r.r.r.r.r.r.r.l.l.r.r.r.ok := by
  apply Work.checked _ 0x78e39c35b1738d8d6c0e5d26b91ad38d9a70d69c6b4e80e71ce1ce39c1b3369b06cd5a366ac35a6b61cd5a03673172e4d96c8d66b3435ac6b5366a035d2e93a5d239b1c6e31b363a39b1c0764e8d69ac6cd3686ad4d9a6b41ad8d6c356c72d8074ba5cb1d46b639726ad900e71ce1d3a39c39c6e0e74738738e701ae4d68d666b4e1acd69c06cd8d9b0d726b91ae4e5c839b1b61cd5a39c07938f2790cd99b26ccd9c1b38d98d9a6ce06b4da366c6cd8072e6371738dc3c0e9749cba46cd63a366c760d69b46cd63a0399a6cd872b5c9c86ad3969ad0da72b50d5ac6cb61ab5355ac0367319b2f13671b88d5a6ce358366b1acd98d66cc00
  decide +kernel

theorem part_llrrllrrrrrrrllrr : start.l.l.r.r.l.l.r.r.r.r.r.r.r.l.l.r.r.ok :=
  Work.join start.l.l.r.r.l.l.r.r.r.r.r.r.r.l.l.r.r (by decide +kernel) part_llrrllrrrrrrrllrrl part_llrrllrrrrrrrllrrr

theorem part_llrrllrrrrrrrllr : start.l.l.r.r.l.l.r.r.r.r.r.r.r.l.l.r.ok :=
  Work.join start.l.l.r.r.l.l.r.r.r.r.r.r.r.l.l.r (by decide +kernel) part_llrrllrrrrrrrllrl part_llrrllrrrrrrrllrr

theorem part_llrrllrrrrrrrll : start.l.l.r.r.l.l.r.r.r.r.r.r.r.l.l.ok :=
  Work.join start.l.l.r.r.l.l.r.r.r.r.r.r.r.l.l (by decide +kernel) part_llrrllrrrrrrrlll part_llrrllrrrrrrrllr

theorem part_llrrllrrrrrrrlrl : start.l.l.r.r.l.l.r.r.r.r.r.r.r.l.r.l.ok := by
  apply Work.checked _ 0x7a6b36683b36399b36036d69acd1ad603e875a6b981bd483ad8d9b1cce3660766c73639c06f2d1c3b46ccd98d9c738e0d9a6cd807acd9a0ecb671b36036d69ad386b5a00e5c669db1366c37690e9747903572e91d466b4e35a70d9c6b638366c6ccd8396b4733981d5ad1d446b5c71e26b638d6c706b4d9a1acd68d5ad026ce4f0e5a74ce436c35b1b3a1b5b06ccd98d9b1b3073398d9cc0d6b4d68d69ad0d83a5a72e46ae5a1a6b635a35b1c366d1acd68359b1b33660e9c6b4e6681d5ad1d4606b59ad19ad68e0bd2c4d5ad1c726cd366c36c35a73346b6076c51d2b59b3471ab5a3820
  decide +kernel

theorem part_llrrllrrrrrrrlrrl : start.l.l.r.r.l.l.r.r.r.r.r.r.r.l.r.r.l.ok := by
  apply Work.checked _ 0x1ce3c4ad9c7363705a8d9ab51cd87535728e6ad41ce16b4da356a6b4d686d356a0d9c3671c98356a72d9c29b638dc7832da6c6cd5a8e6d0672c8357368dc39326e8f4332d5a6ad61ab5356b074e8e9d072c47c7194e5574d5a8e6ad43747a0d20
  decide +kernel

theorem part_llrrllrrrrrrrlrrr : start.l.l.r.r.l.l.r.r.r.r.r.r.r.l.r.r.r.ok := by
  apply Work.checked _ 0x75b1b47535c8dd9033e51b35a399ae435b1ccda0e596b346d8cd66c1acad5a39669acd4078dd478720f33c70d9cc3a5d98c72f31d06bac4e975a6301d1bc71ad87b83d836e078cd6c3d8786b701b938da6c3a7473836c6c6b3587663a369b4036b5396cc3a9ad43a791d3c803b33d4707e507b1c69d8e39c0d69b361b35a1cae5a3665b3350d5a9d2b65a03a72875b1764e5e71b0c3a9adb1038f473368f1c6d8366c78cdc0d6c69cb3586d98d8db1b41b8cb6666b236b61b1cce39601e3a6b51ae46e8f400e715ad368e746b90d8d1cd39c2da6d1ab536861b4cd731d35c8e9e43618dc6e15ada35c8d6ad46d5a835b0e40
  decide +kernel

theorem part_llrrllrrrrrrrlrr : start.l.l.r.r.l.l.r.r.r.r.r.r.r.l.r.r.ok :=
  Work.join start.l.l.r.r.l.l.r.r.r.r.r.r.r.l.r.r (by decide +kernel) part_llrrllrrrrrrrlrrl part_llrrllrrrrrrrlrrr

theorem part_llrrllrrrrrrrlr : start.l.l.r.r.l.l.r.r.r.r.r.r.r.l.r.ok :=
  Work.join start.l.l.r.r.l.l.r.r.r.r.r.r.r.l.r (by decide +kernel) part_llrrllrrrrrrrlrl part_llrrllrrrrrrrlrr

theorem part_llrrllrrrrrrrl : start.l.l.r.r.l.l.r.r.r.r.r.r.r.l.ok :=
  Work.join start.l.l.r.r.l.l.r.r.r.r.r.r.r.l (by decide +kernel) part_llrrllrrrrrrrll part_llrrllrrrrrrrlr

theorem part_llrrllrrrrrrrrll : start.l.l.r.r.l.l.r.r.r.r.r.r.r.r.l.l.ok := by
  apply Work.checked _ 0x1d9c6d239c6e1c9a4e9cd639c399b83671c88dad366b0d9c6d41caa76d86b5a3839c6e1b8e1ca4369d472e6a0d71ae470
  decide +kernel

theorem part_llrrllrrrrrrrrlrl : start.l.l.r.r.l.l.r.r.r.r.r.r.r.r.l.r.l.ok := by
  apply Work.checked _ 0x72b366c69ad35a0d738ce90d9c72576371b0b51cd8dc39c6e0cba6cd8d9b06738e486cae5b385a3671b8e196cd8db1b0b640
  decide +kernel

theorem part_llrrllrrrrrrrrlrrl : start.l.l.r.r.l.l.r.r.r.r.r.r.r.r.l.r.r.l.ok := by
  apply Work.checked _ 0x1b4d8da9b4366b1cd873a39d0353671a6cd8d9c1ad35a35a6b61ad35a06d38e9b439b1b86e36039c6d361acd68d66b43a6d1d3681b8e51ab671a35c9ad1acd35b1b380e66d361b36366c39c7380369b474d6873873639c371c16b358d9ac366c6b635a0d69ad1b35a366b039b1ce1c6cd8e41b5368d69c6d4359ad1b35874da39d0399a366c6cc6cd70d9b06cd8d6c35b1b361ad359b01b4da3671b439b1cd8738dc00
  decide +kernel

theorem part_llrrllrrrrrrrrlrrr : start.l.l.r.r.l.l.r.r.r.r.r.r.r.r.l.r.r.r.ok := by
  apply Work.checked _ 0x1b8dc366c359b1ce361acd8d9a6b40da6c6cd8d9b035c9ad1ce8dc1b38e43a791d3a19ad3668d9ac6cd83671b4dc036786e38738d8e71b0e71b1ce39c06b4d68d66b31b3660733c70e5cc369b474d6836c6e1ce3701d33c9d0b65b26b646b358d66cc1b4d8d69ad00d9b1b86ad8d69ad0d59cada072e6c6e06d38e4c6d3a369b43670d9b1b361b36366c1cb66c0738e70d9b1ad1ce3686cd35a366c6b40da6d1b358d9b035b1b474e8e741b38f1c0f2791d3c8746cd98d9b0d66b1b358366c73636c00
  decide +kernel

theorem part_llrrllrrrrrrrrlrr : start.l.l.r.r.l.l.r.r.r.r.r.r.r.r.l.r.r.ok :=
  Work.join start.l.l.r.r.l.l.r.r.r.r.r.r.r.r.l.r.r (by decide +kernel) part_llrrllrrrrrrrrlrrl part_llrrllrrrrrrrrlrrr

theorem part_llrrllrrrrrrrrlr : start.l.l.r.r.l.l.r.r.r.r.r.r.r.r.l.r.ok :=
  Work.join start.l.l.r.r.l.l.r.r.r.r.r.r.r.r.l.r (by decide +kernel) part_llrrllrrrrrrrrlrl part_llrrllrrrrrrrrlrr

theorem part_llrrllrrrrrrrrl : start.l.l.r.r.l.l.r.r.r.r.r.r.r.r.l.ok :=
  Work.join start.l.l.r.r.l.l.r.r.r.r.r.r.r.r.l (by decide +kernel) part_llrrllrrrrrrrrll part_llrrllrrrrrrrrlr

theorem part_llrrllrrrrrrrrrll : start.l.l.r.r.l.l.r.r.r.r.r.r.r.r.r.l.l.ok := by
  apply Work.checked _ 0x1ccdac3a66cc366c6cd9cc1ad8e66c0e72da8e5c835a761ad39686c6ce3670eb60d9b1b33660e6731b3981d69ad1acd687035d31ae61b359b0dac1b35c9ad06b999ccc733998396cd8d99cc35c6b3980d9d2d66a6b58035a6b471b26cd8d9b0d9b0e6731b33661acd681d6b161ad68b3669b361b472d399a35b03d286cd366730d9b0d9b1b0d9b1acd86cd86cd98d9cc35a7336036b4d68e36435a6b46d1b49b36366c366c366731b38d9c1acd681d66b45c80
  decide +kernel

theorem part_llrrllrrrrrrrrrlr : start.l.l.r.r.l.l.r.r.r.r.r.r.r.r.r.l.r.ok := by
  apply Work.checked _ 0x1e366c6d86b358e66c6cc0eb63a39c7380ecd61ad35a36a1d9cc3671b31b336706cd8d9b00dce398d9a6b3607669b3473639c07a3a93ad86b363666cc35a6cd00ec6b9c6c738d873358e71ac07ce3a74075a6cd83c66b4e5c83ce39a1cd6c38d9b1b3601e671cce36639c6c738d80ece39c74d80eb61cb4e72356b41d9ac3671b386b4d9c1b36366c00ecd89b361bad887a4d6c3e41b635a6cd139c396d49d9b10e6cd689b361bad880
  decide +kernel

theorem part_llrrllrrrrrrrrrl : start.l.l.r.r.l.l.r.r.r.r.r.r.r.r.r.l.ok :=
  Work.join start.l.l.r.r.l.l.r.r.r.r.r.r.r.r.r.l (by decide +kernel) part_llrrllrrrrrrrrrll part_llrrllrrrrrrrrrlr

theorem part_llrrllrrrrrrrrrr : start.l.l.r.r.l.l.r.r.r.r.r.r.r.r.r.r.ok := by
  apply Work.checked _ 0x1adacd69d2e40f935c8e9e41b8d8e71e04e9d2e47d41e5cc731ce38e71c0d9ad46cda1ab5355ad0e9ab5039a0fa878eb633c4d6c746e301e9e4790e5c8f1a1cee5a78b903bc339c70f178c1b6370e751b81a0fa46ce3949b35cc73a374311cad6c5ad35a23954f36a4738d70f1c620ed8729ad373851da6c2f68721af2a8ed4a5cd40
  decide +kernel

theorem part_llrrllrrrrrrrrr : start.l.l.r.r.l.l.r.r.r.r.r.r.r.r.r.ok :=
  Work.join start.l.l.r.r.l.l.r.r.r.r.r.r.r.r.r (by decide +kernel) part_llrrllrrrrrrrrrl part_llrrllrrrrrrrrrr

theorem part_llrrllrrrrrrrr : start.l.l.r.r.l.l.r.r.r.r.r.r.r.r.ok :=
  Work.join start.l.l.r.r.l.l.r.r.r.r.r.r.r.r (by decide +kernel) part_llrrllrrrrrrrrl part_llrrllrrrrrrrrr

theorem part_llrrllrrrrrrr : start.l.l.r.r.l.l.r.r.r.r.r.r.r.ok :=
  Work.join start.l.l.r.r.l.l.r.r.r.r.r.r.r (by decide +kernel) part_llrrllrrrrrrrl part_llrrllrrrrrrrr

theorem part_llrrllrrrrrr : start.l.l.r.r.l.l.r.r.r.r.r.r.ok :=
  Work.join start.l.l.r.r.l.l.r.r.r.r.r.r (by decide +kernel) part_llrrllrrrrrrl part_llrrllrrrrrrr

theorem part_llrrllrrrrr : start.l.l.r.r.l.l.r.r.r.r.r.ok :=
  Work.join start.l.l.r.r.l.l.r.r.r.r.r (by decide +kernel) part_llrrllrrrrrl part_llrrllrrrrrr

theorem part_llrrllrrrr : start.l.l.r.r.l.l.r.r.r.r.ok :=
  Work.join start.l.l.r.r.l.l.r.r.r.r (by decide +kernel) part_llrrllrrrrl part_llrrllrrrrr

theorem part_llrrllrrr : start.l.l.r.r.l.l.r.r.r.ok :=
  Work.join start.l.l.r.r.l.l.r.r.r (by decide +kernel) part_llrrllrrrl part_llrrllrrrr

theorem part_llrrllrr : start.l.l.r.r.l.l.r.r.ok :=
  Work.join start.l.l.r.r.l.l.r.r (by decide +kernel) part_llrrllrrl part_llrrllrrr

theorem part_llrrllr : start.l.l.r.r.l.l.r.ok :=
  Work.join start.l.l.r.r.l.l.r (by decide +kernel) part_llrrllrl part_llrrllrr

theorem part_llrrll : start.l.l.r.r.l.l.ok :=
  Work.join start.l.l.r.r.l.l (by decide +kernel) part_llrrlll part_llrrllr

theorem part_llrrlrlllllll : start.l.l.r.r.l.r.l.l.l.l.l.l.l.ok := by
  apply Work.checked _ 0x1ae366c366b82da6c6ce13599ad346cd6616cd6366c2366b46ccd5a86cd8d9b416b635b0e6c6e09ad358d69ad0d699ad342d99b31acd98435b1b172c9ad8d8b6c6c46cd6c366c2da6c6ce1359acc6cd85b3635b08359ae6d0b46b3d385a1af45639c59b4da39722d02da6c5a9b362d9b11ad635b0b671935a6d16cd886cd8b5365728d69b45cb26d362d9b106d4d6a3a6b504d66c6b361acd8d66b056b366366b0a6ccd98d99b30b56c9ad11acd8d66c359ac6b3582b666cd1acd98536669b336616ccd35b3086cd359b0d9b342cd9b1b616356a6b516cd8a359ac6b35a1acd359ac169b358d9b0b46ad9b0d5a8b69b1416d362d9b1335a35a6d16cd899b0d9b17299ad1b362d9b1335a08
  decide +kernel

theorem part_llrrlrllllllr : start.l.l.r.r.l.r.l.l.l.l.l.l.r.ok := by
  apply Work.checked _ 0x6cd8b4d9b16ce2366c6d172c9b3636c2db1b10e569cac6cd8b4d9c5b3883a6b9587a0b5a6b1b38b4d9c5ca1b3569b07a24d6b1b456d38a6b4da2d9c46cd359b0d66cd0ad9ac6b614d6c9ad916b4da21cab4e568d6c6d15b4e29b4d8b9505cacce366c5b3899b4365cacce08
  decide +kernel

theorem part_llrrlrllllll : start.l.l.r.r.l.r.l.l.l.l.l.l.ok :=
  Work.join start.l.l.r.r.l.r.l.l.l.l.l.l (by decide +kernel) part_llrrlrlllllll part_llrrlrllllllr

theorem part_llrrlrlllllrll : start.l.l.r.r.l.r.l.l.l.l.l.r.l.l.ok := by
  apply Work.checked _ 0x1acd99b0ad66ccd614d728d6cd15b359a29b0d9a6cc6b36359b056cd3663666cd0a6b5a2d9ab446ccd8d9a6cc2b666cc6cd36614eb1758a0b5a6b45b3626d16b3668b5a6d1349ad35a2d9b1353366c6b45b3626b444
  decide +kernel

theorem part_llrrlrlllllrlr : start.l.l.r.r.l.r.l.l.l.l.l.r.l.r.ok := by
  apply Work.checked _ 0x1b338d6998d66c6ccd82d9b1b361b39c13666cc6b4d8d9b05b363668d9a6cd8236999b331ad33635a66c19b33698d99b30d9cc31acd8d99b30b666cc6cd8d9a10d9b46b35a1b36366b505ad8d68dc6c26b4d68d69b0d69a9ad35a0b666cd1acd9846b335a35a66c3666ad46b4cd5ac0b66cc6cd86cd8d9b04d69b1b4d86b4d68d69b416cd8d9b0d9a6cd820da71ad635aa0b66b1ad616cd8c9ad8d6c2da6c46b358d66cd82d6c6b46ce1366cc6cd616b4d6886b635a2e71935a6d16cd88d66b1b3585b4d8d26cd8d6c2d69b441d3a35a9ad504
  decide +kernel

theorem part_llrrlrlllllrl : start.l.l.r.r.l.r.l.l.l.l.l.r.l.ok :=
  Work.join start.l.l.r.r.l.r.l.l.l.l.l.r.l (by decide +kernel) part_llrrlrlllllrll part_llrrlrlllllrlr

theorem part_llrrlrlllllrr : start.l.l.r.r.l.r.l.l.l.l.l.r.r.ok := by
  apply Work.checked _ 0x1b366c366c2d9b1c9359a6b346cd6685b358d9b08d9b1b386cd8d9b416b6368d9b09acd8d9a35a6a6b4d82d99b346b36610d6c6d172c9b3636c2db1b11b8d9b0d9b82d9b1b384d669ad351b359a16cd6366c20da9b46b58d5cb02d9b169b362d9c46b4da2e54da6c5b3621b38b4e568da6c5a9b362d9c41d3a3a6d413666cc6cd8d9b056b366359ac29d8b6c46b34d9a6cc2b666b1b336614e97621b34d9b0d66cd0ad9ac6b614d69ad16d3688d66c6cd86b36359b056b3668d66b0a6cd5a8b5a6b4416cd8b66c4d4cd69b45b3626a4d9b16ce2671b362d9b13308
  decide +kernel

theorem part_llrrlrlllllr : start.l.l.r.r.l.r.l.l.l.l.l.r.ok :=
  Work.join start.l.l.r.r.l.r.l.l.l.l.l.r (by decide +kernel) part_llrrlrlllllrl part_llrrlrlllllrr

theorem part_llrrlrlllll : start.l.l.r.r.l.r.l.l.l.l.l.ok :=
  Work.join start.l.l.r.r.l.r.l.l.l.l.l (by decide +kernel) part_llrrlrllllll part_llrrlrlllllr

theorem part_llrrlrllllrlll : start.l.l.r.r.l.r.l.l.l.l.r.l.l.l.ok := by
  apply Work.checked _ 0x1e5738cec6d861ce337139c6c78e3819da62d74b98d684758e69b1d8d361ad36356a6d0356cb711ad36356a6c3666c6b33580eb46b5a0d770d38dac6b618d99ac6d1cb3c58e701dc5e235a9b1ad3706b4cd637166b1ad01d3ad00f8d78f04f90753671b31ab35a6c0d5b2d91ad35a1b359b039b5a0eccd366c6ce0794d99b31acd606ea0da5b26d339a61b335a635b306d35a6b41ad335a63666b4c35a6d0e69b0769ad0eb4da078ae699cf08d699ad31ad335a61b359ac0e696c9cd8e39b1c1ad35a1b36366c6cd03acd6875a6b400
  decide +kernel
