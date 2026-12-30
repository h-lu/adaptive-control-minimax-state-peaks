module

public import PeakReview.Proofs.MixM4.Part0031

/-! Mixed root 4, leaves 627774 through 647689 of the proposed subdivision.
The unsigned trace checks both children even if an earlier guard could have closed their parent. -/

@[expose] public section

namespace StatePeaks.Proof.Mesh.Fast.M4

set_option maxHeartbeats 40000000
set_option maxRecDepth 32768

theorem part_llrlrrrllrlrrlrrlllllrl : start.l.l.r.l.r.r.r.l.l.r.l.r.r.l.r.r.l.l.l.l.l.r.l.ok := by
  apply Work.checked _ 0x6cced0e8d9cc70d69b31ad4d982d9b4d1b3b41b36366c1b35a366b4136d49a6cd872e5c364dc9c85b4d3c3c635a74db11b4e0d9b08e69b1cd3616ce3366c6369b09ad35a356b4366c5ad35a0e65a74cb510e5a6b363591c9b3638d98d69a6cd09cb6d0e399b1c3666cc6b33660b66d3646cf41b36366c1b35a369ad04754b59acd139a6c7364d85b3336718da73083566ac6acd586acd58d59b2b02
  decide +kernel

theorem part_llrlrrrllrlrrlrrlllllrr : start.l.l.r.l.r.r.r.l.l.r.l.r.r.l.r.r.l.l.l.l.l.r.r.ok := by
  apply Work.checked _ 0x1d68ce6731ad9c0d9cc3b1c6d3721cdac0b699da1e31b3698dad306cd8d9b0d66c6cd81367316b35a1b398b5a6b41da8cd68d9b0e6b49e1b2e711e3365b208d69ad1ad3a1b2d9b41e3365c8b66c4f26cdb0c5b21b58e356b46d4366c5ad3a1b362d9b10399b86cc5b638d98d5a9b1b1b4d831b36366c366c2d9e878c6ce8e706cd8d9b0e71b36046cb4d635b2d9135a6b46b5a1b2d9b41cb65a363a6cd6c38708396c9cb645a6b535a8b91ad356a3696ad42d935a5ad31b2b5a616c86ce2b536715a8d5a9ad16c9ab664d7322dc40e70
  decide +kernel

theorem part_llrlrrrllrlrrlrrlllllr : start.l.l.r.l.r.r.r.l.l.r.l.r.r.l.r.r.l.l.l.l.l.r.ok :=
  Work.join start.l.l.r.l.r.r.r.l.l.r.l.r.r.l.r.r.l.l.l.l.l.r (by decide +kernel) part_llrlrrrllrlrrlrrlllllrl part_llrlrrrllrlrrlrrlllllrr

theorem part_llrlrrrllrlrrlrrlllll : start.l.l.r.l.r.r.r.l.l.r.l.r.r.l.r.r.l.l.l.l.l.ok :=
  Work.join start.l.l.r.l.r.r.r.l.l.r.l.r.r.l.r.r.l.l.l.l.l (by decide +kernel) part_llrlrrrllrlrrlrrllllll part_llrlrrrllrlrrlrrlllllr

theorem part_llrlrrrllrlrrlrrllllrl : start.l.l.r.l.r.r.r.l.l.r.l.r.r.l.r.r.l.l.l.l.r.l.ok := by
  apply Work.checked _ 0x6cc
  decide +kernel

theorem part_llrlrrrllrlrrlrrllllrrll : start.l.l.r.l.r.r.r.l.l.r.l.r.r.l.r.r.l.l.l.l.r.r.l.l.ok := by
  apply Work.checked _ 0x6d8db1370db518dc5ca6db11b369b136d5035ad1b35a0ce5a6c734d1cae5365a8db16a6cd06c4da5b361b658b7245acd35a69b4c3236d4666d361b5366c4f4363b519b05cd3398db169cd1cd9383626cd8b56b0d9ac5b362356a6ccb6443569b991b669b13b41ad36a36cc9d81b366c366c1d2b6c5366c5ca366c5ca6b5636c4365acd89b6c45b2d694d99b174a0d9ad1b35a07563c8dac7660db1b0dc5a9cd1b39361ad94d6a366c5ca6ce41b6c06c6cd9b136d50f518d6c9b59b11b59ac3d035a6b46cd5a0d366c5a9b5636c46d4d6c4ec1ada53666c5ca35a74d6c41b368d9b4136d499b361b59b18cd9d2c173938e635b169ce473693836c20d5a9ab3561ab3563566ac0
  decide +kernel

theorem part_llrlrrrllrlrrlrrllllrrlr : start.l.l.r.l.r.r.r.l.l.r.l.r.r.l.r.r.l.l.l.l.r.r.l.r.ok := by
  apply Work.checked _ 0x1ce3670d5ce0bb271d8c74e8ec986cd8d9b04dc6b86ccd9b0d96cd82369d1d3a1b38ba741da8cd8d9b0ec9c6c7a335a09b36366c5ad3a1b362d9b1035a6b174ce98e674c36c7609b362d9a6cd1d8c4738e70e6730ba99cc7533986ce6c366c1399ac6cd8d9b0d99b3608356a6ad46d8ec2b536715a86b4d68d5729aad40
  decide +kernel

theorem part_llrlrrrllrlrrlrrllllrrl : start.l.l.r.l.r.r.r.l.l.r.l.r.r.l.r.r.l.l.l.l.r.r.l.ok :=
  Work.join start.l.l.r.l.r.r.r.l.l.r.l.r.r.l.r.r.l.l.l.l.r.r.l (by decide +kernel) part_llrlrrrllrlrrlrrllllrrll part_llrlrrrllrlrrlrrllllrrlr

theorem part_llrlrrrllrlrrlrrllllrrrll : start.l.l.r.l.r.r.r.l.l.r.l.r.r.l.r.r.l.l.l.l.r.r.r.l.l.ok := by
  apply Work.checked _ 0x72b3958e715a7362b436566e2b46cd8ad366d15a0
  decide +kernel

theorem part_llrlrrrllrlrrlrrllllrrrlrl : start.l.l.r.l.r.r.r.l.l.r.l.r.r.l.r.r.l.l.l.l.r.r.r.l.r.l.ok := by
  apply Work.checked _ 0x6cd8e366366c6b4d686e35a0d9b1b61d8d86b358d66b0d9b1ac0d666d91adc6c6b3581b3636d9b01b3635a9ad439b3606d3596a366ccdc364366d1b360d69ab561ad359ac039663a59ccb4d8d91b63686cd8e366359ac6b1acd60c6ccd9b1acda0f2366c760d5a9b1b361b36359b0366c366b368d91b36ad81b36366c1ad35a35a6b410
  decide +kernel

theorem part_llrlrrrllrlrrlrrllllrrrlrr : start.l.l.r.l.r.r.r.l.l.r.l.r.r.l.r.r.l.l.l.l.r.r.r.l.r.r.ok := by
  apply Work.checked _ 0x1b399cc6b48d66cd86ce666e60366c6cd9b3603966cb1ce2ce9b161b358e65a738b40e9c369ab51b359b1a1b368d9b06b4d68d69ad04d9ac71b6362d66cb5072d5cb4706b4d68d8e65b6362366c66b66358d5cb406b4ce5c9b0d9b1ab53607386cd8b94dac68d6b46d2738356ca6cd8b946ad4d6b46d8836b46cd682369b361cd5b41e61b3663b06cb3658d66c3566e2c72d06d386cd5b468d9b6c0d9b1b360d69ad1ad35a09d2d66d1c39c4d66d2c35b19ad358d6ac1ce366c31ad5ccc6366e183935ac6d26e1b68c6ad35ac6d88da9a6da06d68da6b410
  decide +kernel

theorem part_llrlrrrllrlrrlrrllllrrrlr : start.l.l.r.l.r.r.r.l.l.r.l.r.r.l.r.r.l.l.l.l.r.r.r.l.r.ok :=
  Work.join start.l.l.r.l.r.r.r.l.l.r.l.r.r.l.r.r.l.l.l.l.r.r.r.l.r (by decide +kernel) part_llrlrrrllrlrrlrrllllrrrlrl part_llrlrrrllrlrrlrrllllrrrlrr

theorem part_llrlrrrllrlrrlrrllllrrrl : start.l.l.r.l.r.r.r.l.l.r.l.r.r.l.r.r.l.l.l.l.r.r.r.l.ok :=
  Work.join start.l.l.r.l.r.r.r.l.l.r.l.r.r.l.r.r.l.l.l.l.r.r.r.l (by decide +kernel) part_llrlrrrllrlrrlrrllllrrrll part_llrlrrrllrlrrlrrllllrrrlr

theorem part_llrlrrrllrlrrlrrllllrrrr : start.l.l.r.l.r.r.r.l.l.r.l.r.r.l.r.r.l.l.l.l.r.r.r.r.ok := by
  apply Work.checked _ 0x1d8cd8e66c399b1d30e4dc9b66c46ccdad35a06cda359b06cd8d6a6b94366cd81b63a0d9b1ad86cd6c16da6c4ec3acd61c369d91d64e0d9b4da1b3703a7036c6c5adb135c873362d9b11b336b35a0eb470d99b1b5a6d0365a6b46b4d86d368d66b90391ab5a35ad90d5ad1b5a0dacd9687872ce5873a4d86d9a4ec366d0da6b58c73904399b1b316cd8db60d9b1c366e1b30e46b635a2e9d1cc738e61b3636c1c86ce34b6d86726cd8da8dc1b4e835b16d686d8b6c473a363b3471b4da0e71b1d98e0e40f195ce29ccadc51b39c366c2b66c536d86c65b370a1ab5356a3b195b38a738adc76140
  decide +kernel

theorem part_llrlrrrllrlrrlrrllllrrr : start.l.l.r.l.r.r.r.l.l.r.l.r.r.l.r.r.l.l.l.l.r.r.r.ok :=
  Work.join start.l.l.r.l.r.r.r.l.l.r.l.r.r.l.r.r.l.l.l.l.r.r.r (by decide +kernel) part_llrlrrrllrlrrlrrllllrrrl part_llrlrrrllrlrrlrrllllrrrr

theorem part_llrlrrrllrlrrlrrllllrr : start.l.l.r.l.r.r.r.l.l.r.l.r.r.l.r.r.l.l.l.l.r.r.ok :=
  Work.join start.l.l.r.l.r.r.r.l.l.r.l.r.r.l.r.r.l.l.l.l.r.r (by decide +kernel) part_llrlrrrllrlrrlrrllllrrl part_llrlrrrllrlrrlrrllllrrr

theorem part_llrlrrrllrlrrlrrllllr : start.l.l.r.l.r.r.r.l.l.r.l.r.r.l.r.r.l.l.l.l.r.ok :=
  Work.join start.l.l.r.l.r.r.r.l.l.r.l.r.r.l.r.r.l.l.l.l.r (by decide +kernel) part_llrlrrrllrlrrlrrllllrl part_llrlrrrllrlrrlrrllllrr

theorem part_llrlrrrllrlrrlrrllll : start.l.l.r.l.r.r.r.l.l.r.l.r.r.l.r.r.l.l.l.l.ok :=
  Work.join start.l.l.r.l.r.r.r.l.l.r.l.r.r.l.r.r.l.l.l.l (by decide +kernel) part_llrlrrrllrlrrlrrlllll part_llrlrrrllrlrrlrrllllr

theorem part_llrlrrrllrlrrlrrlllrll : start.l.l.r.l.r.r.r.l.l.r.l.r.r.l.r.r.l.l.l.r.l.l.ok := by
  apply Work.checked _ 0x6d334d9c5d30d6cc9ad0da6ad365a8358d72c6b34d669b306da86c366c5b4c6cd8b6711ab395a272da98d996c9b362d9906cb91d334d9c5d30d9b16b4e1ad9b10e9ab3665a835a0b5a6d61729b58e46ad9a35ad43706ace568b56b33453569ad2d91b35623665b1b362d991b35626b6359ad4074d9b04
  decide +kernel

theorem part_llrlrrrllrlrrlrrlllrlrl : start.l.l.r.l.r.r.r.l.l.r.l.r.r.l.r.r.l.l.l.r.l.r.l.ok := by
  apply Work.checked _ 0x1cad4dd265cc8b59a72d363a61936696ad46ad9b11b6628d9b16b4e86cd8b66c46ba663274cd5ac7435a9ad640e6b6271a6b4dad236b461b35a369ad05b4b4da372635a6d2d1b4dc83709d2d36d2c6730b699a72d368e98646b366c3c666b0ba669b4f23986c4d9b16b586cd8b59ad06ace9968835a6b46b4d682
  decide +kernel

theorem part_llrlrrrllrlrrlrrlllrlrr : start.l.l.r.l.r.r.r.l.l.r.l.r.r.l.r.r.l.l.l.r.l.r.r.ok := by
  apply Work.checked _ 0x6cd8b5a6d0d9b16cd88f196a6da4cd8d684dac71acd68da86cd8b671355b3620da669ad3a3a61b362d69d0d96cd886d3a669ad3a3a603d19ad8ce61b361b56b0cd9b19b363835b4cd816d6c4f0d3969b5b11d30d69ad1ad35a09b362d5ad0d9b16cd88e59b1b6933635b046b4d68da70d9b16b4da0d6c6cd87335a35b04ea66ad68e86cd8b5a70d9b16cd880e59ac6cb36586e2cd96366c59b62c0c
  decide +kernel

theorem part_llrlrrrllrlrrlrrlllrlr : start.l.l.r.l.r.r.r.l.l.r.l.r.r.l.r.r.l.l.l.r.l.r.ok :=
  Work.join start.l.l.r.l.r.r.r.l.l.r.l.r.r.l.r.r.l.l.l.r.l.r (by decide +kernel) part_llrlrrrllrlrrlrrlllrlrl part_llrlrrrllrlrrlrrlllrlrr

theorem part_llrlrrrllrlrrlrrlllrl : start.l.l.r.l.r.r.r.l.l.r.l.r.r.l.r.r.l.l.l.r.l.ok :=
  Work.join start.l.l.r.l.r.r.r.l.l.r.l.r.r.l.r.r.l.l.l.r.l (by decide +kernel) part_llrlrrrllrlrrlrrlllrll part_llrlrrrllrlrrlrrlllrlr

theorem part_llrlrrrllrlrrlrrlllrrl : start.l.l.r.l.r.r.r.l.l.r.l.r.r.l.r.r.l.l.l.r.r.l.ok := by
  apply Work.checked _ 0x6cd8b66c4d9b16cd88d59b4cb513699b58da86cd36cc23699a6b4e8e986cd2d698d56cd886d359acb60366c6cd86ccd9b05b64e3935a7646db13839b609d2dad0e96d23569d32d446cd8b5a74366c5b362395a6da4ccd44ea6758ea1b34b664d9b16cd880d5a6b351ab358d66b02d66cb516d629b62e51b2d4d6b23694db1b21b334d969b46e4c38b59b1ad34d6619359b2d16d68a356cd86d32d45ad3599b0c9ab4d9a5ad2366ad1074d69ad04
  decide +kernel

theorem part_llrlrrrllrlrrlrrlllrrrl : start.l.l.r.l.r.r.r.l.l.r.l.r.r.l.r.r.l.l.l.r.r.r.l.ok := by
  apply Work.checked _ 0x1d3938f18d9b169d391d36c4dc0dd0b5a69b31ad35a3969b064e5a6b58b6916b4d66b0a37196a736c4e2f1985acd3969b1b4c326cd2d5a8d9b16cd88d5acd14371b1729ad6366c46d635a6b436d41b2d699369c6e1728d69ac69ae6366c41ad35a35a6ad419ab5365a3696a6cd0d95b4a72b946b94db16a0e709b52d9637235a6b91b51ab6c46d3359ad1c0e9ad90b969a6d31ab53968da5a7341c46d4d9b136d4374635a6b1a6d366c46d359b0f40d69ad1ad3568336969cd1ce4e1ad4db168d69cd907384dc96cd874b59ad1c34dd2685b4cd365a7346d3838835a6ad1ab4d59ab02
  decide +kernel

theorem part_llrlrrrllrlrrlrrlllrrrrl : start.l.l.r.l.r.r.r.l.l.r.l.r.r.l.r.r.l.l.l.r.r.r.r.l.ok := by
  apply Work.checked _ 0x6
  decide +kernel

theorem part_llrlrrrllrlrrlrrlllrrrrrl : start.l.l.r.l.r.r.r.l.l.r.l.r.r.l.r.r.l.l.l.r.r.r.r.r.l.ok := by
  apply Work.checked _ 0x1b8b3658d9ad85a7368b439c569b2b46b64e5b22d35a6b45a0
  decide +kernel

theorem part_llrlrrrllrlrrlrrlllrrrrrrl : start.l.l.r.l.r.r.r.l.l.r.l.r.r.l.r.r.l.l.l.r.r.r.r.r.r.l.ok := by
  apply Work.checked _ 0x6d9b13b0eb470da751d68e0e71b53686ce6c0da70db1b174e26ad58d9b11ab65a366c4e6ae65a072d5ac7384d9b16cd88d9b1735a26b4dcc6c41acd63659cb0d9b1ab395818e99b35874ce985b4d9b136d436d518da5cc9b66c46cda6c4db540d69ad1b359a08dab561e1ce36366c1e39c3707569ac3a35c9ae4369ad639c1b9b016b56366c4db560db546396c5b626b54da6c46d359ad0ed40d66c6cd86b358d66c09ad35a359ad0d9b316b4d6836d466c6d361b4d9b13d0d68ed466b410
  decide +kernel

theorem part_llrlrrrllrlrrlrrlllrrrrrrr : start.l.l.r.l.r.r.r.l.l.r.l.r.r.l.r.r.l.l.l.r.r.r.r.r.r.r.ok := by
  apply Work.checked _ 0x6d5ad0e356a367526c36d362761b361b56b43c3999ccc0b6ac6cd89ba1b6a31b4d8b64dab1b36236ac6cd89b6a06b5a35a6ad04d9b16b935a1b3962d9b11b8cb539b62716e8c88da6c5ad35a1b636a6362d726b41b6a333968da9ad89b86b46da8cd68272b5a3a8d69ad1ab58366c5ad35a1cab66c40
  decide +kernel

theorem part_llrlrrrllrlrrlrrlllrrrrrr : start.l.l.r.l.r.r.r.l.l.r.l.r.r.l.r.r.l.l.l.r.r.r.r.r.r.ok :=
  Work.join start.l.l.r.l.r.r.r.l.l.r.l.r.r.l.r.r.l.l.l.r.r.r.r.r.r (by decide +kernel) part_llrlrrrllrlrrlrrlllrrrrrrl part_llrlrrrllrlrrlrrlllrrrrrrr

theorem part_llrlrrrllrlrrlrrlllrrrrr : start.l.l.r.l.r.r.r.l.l.r.l.r.r.l.r.r.l.l.l.r.r.r.r.r.ok :=
  Work.join start.l.l.r.l.r.r.r.l.l.r.l.r.r.l.r.r.l.l.l.r.r.r.r.r (by decide +kernel) part_llrlrrrllrlrrlrrlllrrrrrl part_llrlrrrllrlrrlrrlllrrrrrr

theorem part_llrlrrrllrlrrlrrlllrrrr : start.l.l.r.l.r.r.r.l.l.r.l.r.r.l.r.r.l.l.l.r.r.r.r.ok :=
  Work.join start.l.l.r.l.r.r.r.l.l.r.l.r.r.l.r.r.l.l.l.r.r.r.r (by decide +kernel) part_llrlrrrllrlrrlrrlllrrrrl part_llrlrrrllrlrrlrrlllrrrrr

theorem part_llrlrrrllrlrrlrrlllrrr : start.l.l.r.l.r.r.r.l.l.r.l.r.r.l.r.r.l.l.l.r.r.r.ok :=
  Work.join start.l.l.r.l.r.r.r.l.l.r.l.r.r.l.r.r.l.l.l.r.r.r (by decide +kernel) part_llrlrrrllrlrrlrrlllrrrl part_llrlrrrllrlrrlrrlllrrrr

theorem part_llrlrrrllrlrrlrrlllrr : start.l.l.r.l.r.r.r.l.l.r.l.r.r.l.r.r.l.l.l.r.r.ok :=
  Work.join start.l.l.r.l.r.r.r.l.l.r.l.r.r.l.r.r.l.l.l.r.r (by decide +kernel) part_llrlrrrllrlrrlrrlllrrl part_llrlrrrllrlrrlrrlllrrr

theorem part_llrlrrrllrlrrlrrlllr : start.l.l.r.l.r.r.r.l.l.r.l.r.r.l.r.r.l.l.l.r.ok :=
  Work.join start.l.l.r.l.r.r.r.l.l.r.l.r.r.l.r.r.l.l.l.r (by decide +kernel) part_llrlrrrllrlrrlrrlllrl part_llrlrrrllrlrrlrrlllrr

theorem part_llrlrrrllrlrrlrrlll : start.l.l.r.l.r.r.r.l.l.r.l.r.r.l.r.r.l.l.l.ok :=
  Work.join start.l.l.r.l.r.r.r.l.l.r.l.r.r.l.r.r.l.l.l (by decide +kernel) part_llrlrrrllrlrrlrrllll part_llrlrrrllrlrrlrrlllr

theorem part_llrlrrrllrlrrlrrllrll : start.l.l.r.l.r.r.r.l.l.r.l.r.r.l.r.r.l.l.r.l.l.ok := by
  apply Work.checked _ 0x1b59ac636c8dacd8e46d9a0ec71b1b64da0db1366c6cb61b36371b0d6c6e09b34d9c5b4e8738b9c41b34d9a366c5ad3686cd8b69b40d9d38d3a7474c06b2d66ce136739c37308d69b1cb926ce9d1d38732e9807632d6c744e65ad8e88d9d3a1b3619b356a366c26e363366ad46cd8436a6d4762b66c7613996cd8ec206d8da0da6c5ad935a1b362d9b11acd9c5b4e872e710db34d96c0d7386b983669ad1d8e1ad3a36635a746b4e836c1b398e99a74ce9860d9b98db09b569ab506d3686cd34e7174e8738b991b63b0359cce6365b0e6039c0
  decide +kernel

theorem part_llrlrrrllrlrrlrrllrlr : start.l.l.r.l.r.r.r.l.l.r.l.r.r.l.r.r.l.l.r.l.r.ok := by
  apply Work.checked _ 0x6d9c4ec363acd61c6c36c9d1b1d8e360e4d9b1b616b358db1c26cd63731b11b34d5a35b1b386cd84d9ccba639973206cd8b5a69365b323596b3626cd9b1b6106cd8d5cc9aba6439c6cda07638369b1b4d874ccda6c19b36c6c4dab535a836cb98d96c8766c0d96a6e646b66c6d84eb360399b4da1b39c0e90
  decide +kernel

theorem part_llrlrrrllrlrrlrrllrl : start.l.l.r.l.r.r.r.l.l.r.l.r.r.l.r.r.l.l.r.l.ok :=
  Work.join start.l.l.r.l.r.r.r.l.l.r.l.r.r.l.r.r.l.l.r.l (by decide +kernel) part_llrlrrrllrlrrlrrllrll part_llrlrrrllrlrrlrrllrlr

theorem part_llrlrrrllrlrrlrrllrrll : start.l.l.r.l.r.r.r.l.l.r.l.r.r.l.r.r.l.l.r.r.l.l.ok := by
  apply Work.checked _ 0x1b362d9c9365b362366c6d85b3626cb726c435b26ad1b362d9d31356cd8835733471b32d367173231d33572b1174cd5d33137226cd365b0e636716cc9b38b6711c359a732d39973230b56cd1b61d334d9c5d30c74e35cb110
  decide +kernel

theorem part_llrlrrrllrlrrlrrllrrlr : start.l.l.r.l.r.r.r.l.l.r.l.r.r.l.r.r.l.l.r.r.l.r.ok := by
  apply Work.checked _ 0x1b393a6731b2d86cd8ec0d9ad35a3b1c0b66cd8ec174cd3a6730d9ad1b39c09b362da9ad8d9b04366cb6356a3a46d6685b9366c6cd86cd8db03a6b3635b1d808d69d1b4c6b4e8da741b362d69ad0e5b3385b3621cba635a7474c6cd8b5a7406cb64d96c8e6c35a6b46e06b4e3935a6b46d30d9b1acd68359ad1b386b35a359b41b0d6d4c6e1b4cd35a7474c3074e8e9d0e7174e0f19ad8ec1b8d874ce9d0d6dc3c04d9b1b362d69b4366c5b3620d56c9b651b3686ad36a366c0da7474c74e8e9c1b362d69ad0dc6c5b3621ae635a74726cd8b69c06cb64d96c8d9b0d69ad1b3601ce0
  decide +kernel

theorem part_llrlrrrllrlrrlrrllrrl : start.l.l.r.l.r.r.r.l.l.r.l.r.r.l.r.r.l.l.r.r.l.ok :=
  Work.join start.l.l.r.l.r.r.r.l.l.r.l.r.r.l.r.r.l.l.r.r.l (by decide +kernel) part_llrlrrrllrlrrlrrllrrll part_llrlrrrllrlrrlrrllrrlr

theorem part_llrlrrrllrlrrlrrllrrr : start.l.l.r.l.r.r.r.l.l.r.l.r.r.l.r.r.l.l.r.r.r.ok := by
  apply Work.checked _ 0x6cb65b1b2d918d6b3562357336399b0d1b59ac60db34da2761b1ad9a6cb4636d20d6c7439c5d31ce2e647336399ce0e99b1ccd826cd8d9b16ce26cd8b671074ce98e99d30db1b16b4d686d8dc2de1b10d6c6b4e8e98d69d1b4e8073398dcc2d9b1b361b3636c1359ad1ab670d5b08e99cc732e61b3636d1b0d9b1b3609b3636716d3a1b38b67101cad9356c8d9b1b616cdb09b362e6c435a9ad47632db1d84e65b63881d3a0db26c5ad99365a86d362da6c46b4d5a36716ce26ad9c436cb98d96c8366c3669b361a6b4da35a70d69b46b4da0c6b633a669d3a3a610d59ac6e63626d96c9b2d907386b358d9c5b4e86b6710dccd8d96c0d6c6b40d0
  decide +kernel

theorem part_llrlrrrllrlrrlrrllrr : start.l.l.r.l.r.r.r.l.l.r.l.r.r.l.r.r.l.l.r.r.ok :=
  Work.join start.l.l.r.l.r.r.r.l.l.r.l.r.r.l.r.r.l.l.r.r (by decide +kernel) part_llrlrrrllrlrrlrrllrrl part_llrlrrrllrlrrlrrllrrr

theorem part_llrlrrrllrlrrlrrllr : start.l.l.r.l.r.r.r.l.l.r.l.r.r.l.r.r.l.l.r.ok :=
  Work.join start.l.l.r.l.r.r.r.l.l.r.l.r.r.l.r.r.l.l.r (by decide +kernel) part_llrlrrrllrlrrlrrllrl part_llrlrrrllrlrrlrrllrr

theorem part_llrlrrrllrlrrlrrll : start.l.l.r.l.r.r.r.l.l.r.l.r.r.l.r.r.l.l.ok :=
  Work.join start.l.l.r.l.r.r.r.l.l.r.l.r.r.l.r.r.l.l (by decide +kernel) part_llrlrrrllrlrrlrrlll part_llrlrrrllrlrrlrrllr

theorem part_llrlrrrllrlrrlrrlrlll : start.l.l.r.l.r.r.r.l.l.r.l.r.r.l.r.r.l.r.l.l.l.ok := by
  apply Work.checked _ 0x74b3ac7a1e71b0f4e06e879d437036e361ad9b1b61b36381d1b59b33431d69b0f3836ce1d5390d99a66d8d8d9c366c0ece361da7079c6c3ce06f23666980ecd86766c386b47668ecd839e4364793ce0d8d98ecd871a1b362d9b1366c5b21b2b4d9b0d5698d9b19b34d9b0d9a6cd8346cd8cd987386b4b66cd864d996c8c356a3ad36879c1ad35a34d8d998b669969b2c721b2d90ece19cb35393566a61ad475b1b43c8d59ab9c0d6a0d6969acd62d916cd9b16c89b366968b66ab440e71b387330
  decide +kernel

theorem part_llrlrrrllrlrrlrrlrllrl : start.l.l.r.l.r.r.r.l.l.r.l.r.r.l.r.r.l.r.l.l.r.l.ok := by
  apply Work.checked _ 0x1b4e8e70e718
  decide +kernel

theorem part_llrlrrrllrlrrlrrlrllrrl : start.l.l.r.l.r.r.r.l.l.r.l.r.r.l.r.r.l.r.l.l.r.r.l.ok := by
  apply Work.checked _ 0x1e4e35726ae4363b4d87670766c3b381ad0d9b1b1e4f23a79c0e60d9aad16cd89b362d9b10d69ad1c9ad935a391ae6c635a39365b3689b2d91ce06b46cccd4d9c3659b29b360d9b19b33663669b360c73633661b8e1b362d9a6cd86cd366c1366c5b23670355b286b2d64d69b172d3688d8f276706b4d639396c9ac6ce06b581b362e4d6a6b516c8b59a5b26cad94d95a8cd9b1135a5a6b4da2dc45b3569ac5b348c0
  decide +kernel

theorem part_llrlrrrllrlrrlrrlrllrrr : start.l.l.r.l.r.r.r.l.l.r.l.r.r.l.r.r.l.r.l.l.r.r.r.ok := by
  apply Work.checked _ 0x1bac39e671b038dd618f5b1b0e3b58db070753e60ed8e361db1b601f339c39983d3b1e70036672799cecc1ae06d8e36c70d9a6cd873a06b99c9b63a36606ecce0e67275b1c0dccd0759b361b366c0dce0eca6cd66b0dad06cd66c6b239c0f336e60d9c1ec741ad9b0e70ea9d3a039c6ce636c369b4371c74e0769c6c3ad8db03b4db90e7076c6d800
  decide +kernel

theorem part_llrlrrrllrlrrlrrlrllrr : start.l.l.r.l.r.r.r.l.l.r.l.r.r.l.r.r.l.r.l.l.r.r.ok :=
  Work.join start.l.l.r.l.r.r.r.l.l.r.l.r.r.l.r.r.l.r.l.l.r.r (by decide +kernel) part_llrlrrrllrlrrlrrlrllrrl part_llrlrrrllrlrrlrrlrllrrr

theorem part_llrlrrrllrlrrlrrlrllr : start.l.l.r.l.r.r.r.l.l.r.l.r.r.l.r.r.l.r.l.l.r.ok :=
  Work.join start.l.l.r.l.r.r.r.l.l.r.l.r.r.l.r.r.l.r.l.l.r (by decide +kernel) part_llrlrrrllrlrrlrrlrllrl part_llrlrrrllrlrrlrrlrllrr

theorem part_llrlrrrllrlrrlrrlrll : start.l.l.r.l.r.r.r.l.l.r.l.r.r.l.r.r.l.r.l.l.ok :=
  Work.join start.l.l.r.l.r.r.r.l.l.r.l.r.r.l.r.r.l.r.l.l (by decide +kernel) part_llrlrrrllrlrrlrrlrlll part_llrlrrrllrlrrlrrlrllr

theorem part_llrlrrrllrlrrlrrlrlrll : start.l.l.r.l.r.r.r.l.l.r.l.r.r.l.r.r.l.r.l.r.l.l.ok := by
  apply Work.checked _ 0x1ce334
  decide +kernel

theorem part_llrlrrrllrlrrlrrlrlrlrll : start.l.l.r.l.r.r.r.l.l.r.l.r.r.l.r.r.l.r.l.r.l.r.l.l.ok := by
  apply Work.checked _ 0x6d9b0dd0e366c70d69b26d3360b67346ce1b3636c1cda13749a73472d6c70d93727216d38d369b46ce0d88e69b1cd3616ce336c639b09ad35a356b4366c5ad35a0d5a6ccb510d66b34d647386cce4d969ad09ad9b1b438d9b1c3666cc6d3360b674d1b3c1b3636c1b5a366c8472dad139a6c734d85b38cdb18d9ac20d59ab1b2cd961ab3563566ac0
  decide +kernel

theorem part_llrlrrrllrlrrlrrlrlrlrlr : start.l.l.r.l.r.r.r.l.l.r.l.r.r.l.r.r.l.r.l.r.l.r.l.r.ok := by
  apply Work.checked _ 0x1b56cc35a6cd839cd82de1b136d386cd8d9b0d9a6cd81736b08d99da1d1b3398f06cd8d9b0d66c6cd8135a72d1acd687336c62d69ad076a335c8d9b0e6c9e1b2e711e3365b208d69ad1b4e86cd68d9b41ccd9722d9939b3631721b53395ad1b50d69ad1ad3a1b362d69ad00ec6b4d85d5a25cb4d726c6c6b3609b5a38da6cd86d82d9cc4dad31b36366c3669b3605cdcc2399da1d1b3398e86cd8d9b0e59b1b36046cb66c3636ca4d69ad1ad61b4d68d9b41cb65a2d9b139b36316c80d9b1b3615a9ad35b22b51ad2d6935a5ad22d93656cc9b2b6645b21b363668ad4d6c9cb6456a365a6b15a9b2d98d99b30ad940
  decide +kernel

theorem part_llrlrrrllrlrrlrrlrlrlrl : start.l.l.r.l.r.r.r.l.l.r.l.r.r.l.r.r.l.r.l.r.l.r.l.ok :=
  Work.join start.l.l.r.l.r.r.r.l.l.r.l.r.r.l.r.r.l.r.l.r.l.r.l (by decide +kernel) part_llrlrrrllrlrrlrrlrlrlrll part_llrlrrrllrlrrlrrlrlrlrlr

theorem part_llrlrrrllrlrrlrrlrlrlrr : start.l.l.r.l.r.r.r.l.l.r.l.r.r.l.r.r.l.r.l.r.l.r.r.ok := by
  apply Work.checked _ 0x7670ece0dc5b361b1b65b223671a66cd8db0db1c35b361b03acd875a6d07670ece06cd9c698356a56a6ccd63666c2b651b362d9b13596c9b2d45acd886b4d69a95aa35a6b40f4e871d539c35ad44738db361b1c875b1b60e3b8d86c3a71b81ab3958d69b2b4359ab46b4d680
  decide +kernel

theorem part_llrlrrrllrlrrlrrlrlrlr : start.l.l.r.l.r.r.r.l.l.r.l.r.r.l.r.r.l.r.l.r.l.r.ok :=
  Work.join start.l.l.r.l.r.r.r.l.l.r.l.r.r.l.r.r.l.r.l.r.l.r (by decide +kernel) part_llrlrrrllrlrrlrrlrlrlrl part_llrlrrrllrlrrlrrlrlrlrr

theorem part_llrlrrrllrlrrlrrlrlrl : start.l.l.r.l.r.r.r.l.l.r.l.r.r.l.r.r.l.r.l.r.l.ok :=
  Work.join start.l.l.r.l.r.r.r.l.l.r.l.r.r.l.r.r.l.r.l.r.l (by decide +kernel) part_llrlrrrllrlrrlrrlrlrll part_llrlrrrllrlrrlrrlrlrlr

theorem part_llrlrrrllrlrrlrrlrlrrl : start.l.l.r.l.r.r.r.l.l.r.l.r.r.l.r.r.l.r.l.r.r.l.ok := by
  apply Work.checked _ 0x1ce334
  decide +kernel

theorem part_llrlrrrllrlrrlrrlrlrrrlll : start.l.l.r.l.r.r.r.l.l.r.l.r.r.l.r.r.l.r.l.r.r.r.l.l.l.ok := by
  apply Work.checked _ 0x1b2b652d9b166cd8b44e7167362c5b362d366d1688
  decide +kernel

theorem part_llrlrrrllrlrrlrrlrlrrrllrl : start.l.l.r.l.r.r.r.l.l.r.l.r.r.l.r.r.l.r.l.r.r.r.l.l.r.l.ok := by
  apply Work.checked _ 0x6e2d9ad46365ce30e70da5ad26cb5a44e6c672b94e65cc8c6b9b461c9ad4b56a4d96ad488d6a366b466cd8d9b0d9b1b360d1b363366c61b361ad4b66cd864d696cc8c6cd8b66c4d9b16cd88cd66b1acd686b358d66b41a357326ad9919b664db348d0e70d95b296cd8cd66b4626ad962d9b2c461ab50
  decide +kernel

theorem part_llrlrrrllrlrrlrrlrlrrrllrr : start.l.l.r.l.r.r.r.l.l.r.l.r.r.l.r.r.l.r.l.r.r.r.l.l.r.r.ok := by
  apply Work.checked _ 0x6ce2d3671722d9b16c9b362e71135a6ad45ab536716cd88c39c35b49cb5a9136716ce272e45b362d9b139b17362272b94d5b22d9b16cd89b362d9b11866b5a4da5ab52235a36696cd26cd8b66c466cd8d9b0d9b1b360c6b4d9b16cd88cd9b1b361acd6359ac186d386ad4b71738935a97362d9b188c6cd8b66c4d9b16cd88cd9b1b361b36366c1a366c5b3626cd8b66c469acd68d66b4359ad1acd683439356a5cd8b9b1272b652d9ad19acd68c461ad0
  decide +kernel

theorem part_llrlrrrllrlrrlrrlrlrrrllr : start.l.l.r.l.r.r.r.l.l.r.l.r.r.l.r.r.l.r.l.r.r.r.l.l.r.ok :=
  Work.join start.l.l.r.l.r.r.r.l.l.r.l.r.r.l.r.r.l.r.l.r.r.r.l.l.r (by decide +kernel) part_llrlrrrllrlrrlrrlrlrrrllrl part_llrlrrrllrlrrlrrlrlrrrllrr

theorem part_llrlrrrllrlrrlrrlrlrrrll : start.l.l.r.l.r.r.r.l.l.r.l.r.r.l.r.r.l.r.l.r.r.r.l.l.ok :=
  Work.join start.l.l.r.l.r.r.r.l.l.r.l.r.r.l.r.r.l.r.l.r.r.r.l.l (by decide +kernel) part_llrlrrrllrlrrlrrlrlrrrlll part_llrlrrrllrlrrlrrlrlrrrllr

theorem part_llrlrrrllrlrrlrrlrlrrrlr : start.l.l.r.l.r.r.r.l.l.r.l.r.r.l.r.r.l.r.l.r.r.r.l.r.ok := by
  apply Work.checked _ 0x6cd8b64d96c8e70d9b137326d17363689b362d9b11ce1b4d6d223636569b361ad31b3633669b361b34d9b04d9b19b36366c2366c35a5b8a6cad9461ad0d5a726b49b2d935a39c35a9ad11b4766c33659b29b361ab354c35a0d5ca5b2ce6c589ab652d9cd2d10
  decide +kernel

theorem part_llrlrrrllrlrrlrrlrlrrrl : start.l.l.r.l.r.r.r.l.l.r.l.r.r.l.r.r.l.r.l.r.r.r.l.ok :=
  Work.join start.l.l.r.l.r.r.r.l.l.r.l.r.r.l.r.r.l.r.l.r.r.r.l (by decide +kernel) part_llrlrrrllrlrrlrrlrlrrrll part_llrlrrrllrlrrlrrlrlrrrlr

theorem part_llrlrrrllrlrrlrrlrlrrrrll : start.l.l.r.l.r.r.r.l.l.r.l.r.r.l.r.r.l.r.l.r.r.r.r.l.l.ok := by
  apply Work.checked _ 0x1ad9b0e6b3683c359b1c35a9ad386b4ce5839c366d8d1b3706cd8db06da36c84e96cda387272cda5a1ada638d66c6b5a0dc4e5acd8e86e21ce1b34d8d98da6cd1b6337039c236cc6c9b1d8d9361ce1b370e35b1c369ad09ad3568d726b43999b4b45cb66c4d5a0d99729b4cd8b6c7184359b2cb5646d8db06cce6365a6b431b38db1b1b336c0ec366c7435c9b1cb9361ad936365a0da70d9b36346cdb41b3635b06d35a35a6b411cd6c6d835ab518d9b1b4e31b1da366c6361b386cdb438d9b1c35a6c9b2d0c0
  decide +kernel
