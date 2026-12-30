module

public import PeakReview.Proofs.MixZ13.Part0016

/-! Mixed root zero, proposed leaf ranks 12290470 through 12312828. Every instruction is checked by kernel reduction. -/

@[expose] public section

namespace StatePeaks.Proof.Mesh.Fast.M0

set_option maxHeartbeats 40000000
set_option maxRecDepth 32768

theorem part_llllllrlrrrrlrllllrrrlrrl : start.l.l.l.l.l.l.r.l.r.r.r.r.l.r.l.l.l.l.r.r.r.l.r.r.l.ok := by
  apply Work.checked _ 0x6cd359b0e9b60d66cc6cda0d66cc6b4d686ad9359ac0d69b1b4d86ce367036b46c6d68d86ce36703666c6cc6d63686b3366369ad06ccd4d9b1b34365a9b34d6681aae635b0d5b1acda06d5a3636a70e71ce03666cc6e38db1c1ad366c1ad4dc39b0da6c7360d9b1b360738ce718da6d1ce1b4d68e7035a6ccd98359ac6cda1ad35a1ab5366b435a6b41b8d8d9b00
  decide +kernel

theorem part_llllllrlrrrrlrllllrrrlrrr : start.l.l.l.l.l.l.r.l.r.r.r.r.l.r.l.l.l.l.r.r.r.l.r.r.r.ok := by
  apply Work.checked _ 0x1b636c3a7435b1ad61d3b0366b47361ad35a366b40d9b1ad8d86ce70356a6b4d9a1ad359b306b4d6b0dad41ad8db0d9b0369a74e1ad358ec741b336635a6a6b4d681ad356c366b41b5636ad0da9b5439d1b80e5b31b3371c1ad366c1ad35a39d0da6b46e0db1b61b358dc0e6731b3606ae663669d38d8369ad835a69d31ad358da741b3366359a9b4d81acd68d9b00
  decide +kernel

theorem part_llllllrlrrrrlrllllrrrlrr : start.l.l.l.l.l.l.r.l.r.r.r.r.l.r.l.l.l.l.r.r.r.l.r.r.ok :=
  Work.join start.l.l.l.l.l.l.r.l.r.r.r.r.l.r.l.l.l.l.r.r.r.l.r.r (by decide +kernel) part_llllllrlrrrrlrllllrrrlrrl part_llllllrlrrrrlrllllrrrlrrr

theorem part_llllllrlrrrrlrllllrrrlr : start.l.l.l.l.l.l.r.l.r.r.r.r.l.r.l.l.l.l.r.r.r.l.r.ok :=
  Work.join start.l.l.l.l.l.l.r.l.r.r.r.r.l.r.l.l.l.l.r.r.r.l.r (by decide +kernel) part_llllllrlrrrrlrllllrrrlrl part_llllllrlrrrrlrllllrrrlrr

theorem part_llllllrlrrrrlrllllrrrl : start.l.l.l.l.l.l.r.l.r.r.r.r.l.r.l.l.l.l.r.r.r.l.ok :=
  Work.join start.l.l.l.l.l.l.r.l.r.r.r.r.l.r.l.l.l.l.r.r.r.l (by decide +kernel) part_llllllrlrrrrlrllllrrrll part_llllllrlrrrrlrllllrrrlr

theorem part_llllllrlrrrrlrllllrrrr : start.l.l.l.l.l.l.r.l.r.r.r.r.l.r.l.l.l.l.r.r.r.r.ok := by
  apply Work.checked _ 0x6e719ae631ad983738ce66c635a83b1d8366e2e744e746c6d36c39c0d6c9ccd9c06ce7174e89b636c39c36b1ad61ce81ad4d6733601da63ad380da6d1cc733670d9b0d9b1b41b4db0dc3669b36361b3661ad8da06b5a6cd873835ad35b0e701adc636730d69ad836c6c6cd68db07336706ce635b0365ce8c6ce366d1b06d366c1ad35a39b43669b361b4d68366c6b63683666cd86cd80e672e6366c35a6c1b4e3719ce31ccd9c1ad35b003b4c791b1b66d18dcd8c39c1ae6635b30eb1d43999b4e31cccda6c61b66373300
  decide +kernel

theorem part_llllllrlrrrrlrllllrrr : start.l.l.l.l.l.l.r.l.r.r.r.r.l.r.l.l.l.l.r.r.r.ok :=
  Work.join start.l.l.l.l.l.l.r.l.r.r.r.r.l.r.l.l.l.l.r.r.r (by decide +kernel) part_llllllrlrrrrlrllllrrrl part_llllllrlrrrrlrllllrrrr

theorem part_llllllrlrrrrlrllllrr : start.l.l.l.l.l.l.r.l.r.r.r.r.l.r.l.l.l.l.r.r.ok :=
  Work.join start.l.l.l.l.l.l.r.l.r.r.r.r.l.r.l.l.l.l.r.r (by decide +kernel) part_llllllrlrrrrlrllllrrl part_llllllrlrrrrlrllllrrr

theorem part_llllllrlrrrrlrllllr : start.l.l.l.l.l.l.r.l.r.r.r.r.l.r.l.l.l.l.r.ok :=
  Work.join start.l.l.l.l.l.l.r.l.r.r.r.r.l.r.l.l.l.l.r (by decide +kernel) part_llllllrlrrrrlrllllrl part_llllllrlrrrrlrllllrr

theorem part_llllllrlrrrrlrllll : start.l.l.l.l.l.l.r.l.r.r.r.r.l.r.l.l.l.l.ok :=
  Work.join start.l.l.l.l.l.l.r.l.r.r.r.r.l.r.l.l.l.l (by decide +kernel) part_llllllrlrrrrlrlllll part_llllllrlrrrrlrllllr

theorem part_llllllrlrrrrlrlllr : start.l.l.l.l.l.l.r.l.r.r.r.r.l.r.l.l.l.r.ok := by
  apply Work.checked _ 0x79c4f388db34e6366c3966b06d69c6c1d3a33a761b0d99ce30d99a9acd46d3635a6b41ad35a8d69ab506b4d9c366c0e6674e361ad46b366ac366b543c701b99ce1b1b39c361b33660dccd8d8e71b1b0d66b01cd99b30d9b46c6d361b33661b3636366c0e7331b3398d66c359b0d6cc6d87380db3638e63666c1b69b1b1b361acd8074cd3663696ce626b46d693a1b2e935a36a7403cc9c6cb6673898dacd68c6d0d6ccd19b5a6d18da0d9ad3680f63b0bb1d84e717321ec745d8e89ab40e715ccb646cb66365b2365a6cb439b2d473666835a6e0d6ac731b0732b68d66c6e5346cd1ad3907b1d85b89ab43d38b53580
  decide +kernel

theorem part_llllllrlrrrrlrlll : start.l.l.l.l.l.l.r.l.r.r.r.r.l.r.l.l.l.ok :=
  Work.join start.l.l.l.l.l.l.r.l.r.r.r.r.l.r.l.l.l (by decide +kernel) part_llllllrlrrrrlrllll part_llllllrlrrrrlrlllr

theorem part_llllllrlrrrrlrllrlllllll : start.l.l.l.l.l.l.r.l.r.r.r.r.l.r.l.l.r.l.l.l.l.l.l.l.ok := by
  apply Work.checked _ 0x1ad8d8d66c6c36cc6d66835a6cd83666b34d1b363666b06b64d99acc0d66cd1d3a1ad36c1acd98d9ad0da6b580dad91b1ba361b5a363746c0d66b46c6b8d6361ad698d6b4c1b3635a6b06b34d6363671a6b1a36666b1b33358365b31b34d3636699a06cd358e9c35a6cd0d99a9ad3586b4d66a06b4d96a36a36b46c369c6ce039c5ce26d36c36366b61b81ae4d99b306ccd6639d835b273835b26b474d683669b1cd86cd39b01ce2e9d136c6d86c6b635b0e7035b26ccd983599b31d3a1ab4d9b06b3535a35a6b3506b36368d66d00
  decide +kernel

theorem part_llllllrlrrrrlrllrllllllrl : start.l.l.l.l.l.l.r.l.r.r.r.r.l.r.l.l.r.l.l.l.l.l.l.r.l.ok := by
  apply Work.checked _ 0x6cd8ce673863666cc35a6b61ce86cd8d9b0e741ad35a35a6d0733366c6c35a6cc0e67319ce39c386ccd986cd8d9a3a74366c6b3474e835a6b46b358d683671ad361b3580
  decide +kernel

theorem part_llllllrlrrrrlrllrllllllrr : start.l.l.l.l.l.l.r.l.r.r.r.r.l.r.l.l.r.l.l.l.l.l.l.r.r.ok := by
  apply Work.checked _ 0x1b335a6c6c3699ad35a3660f31d983699acd86b4d8d9c6b1b306d98db4c0d99ac6ce34d9686cd8d9ac1acd8d9b1b1ab4366c6b3580db1ad87386b635b0e741ad35a39c35a6cd1b3680d5a99acd4c6b38d999b072d93599accc1ad935b30e9ad906ccd635a6b435a9acd60d69ad1ad35a03666d3639873366686d98dcc1ad368d9c6b86cd0d69b1b3360db4e1b69c07334d63666c366b1acd835a6c6c6ad1b38d8d61b3358d99ac06b6368e70d9a6cd1d3a0d69ac6cd86cd3668d69ad01b34cd936666c6b34365a9acccd598365a6b3586b4d96a0d59acd46ad5a1ab636b00
  decide +kernel

theorem part_llllllrlrrrrlrllrllllllr : start.l.l.l.l.l.l.r.l.r.r.r.r.l.r.l.l.r.l.l.l.l.l.l.r.ok :=
  Work.join start.l.l.l.l.l.l.r.l.r.r.r.r.l.r.l.l.r.l.l.l.l.l.l.r (by decide +kernel) part_llllllrlrrrrlrllrllllllrl part_llllllrlrrrrlrllrllllllrr

theorem part_llllllrlrrrrlrllrllllll : start.l.l.l.l.l.l.r.l.r.r.r.r.l.r.l.l.r.l.l.l.l.l.l.ok :=
  Work.join start.l.l.l.l.l.l.r.l.r.r.r.r.l.r.l.l.r.l.l.l.l.l.l (by decide +kernel) part_llllllrlrrrrlrllrlllllll part_llllllrlrrrrlrllrllllllr

theorem part_llllllrlrrrrlrllrlllllr : start.l.l.l.l.l.l.r.l.r.r.r.r.l.r.l.l.r.l.l.l.l.l.r.ok := by
  apply Work.checked _ 0x7663b30bb1d61b0e7173a30d666b31b38d63366c6b461b58dac366b61ccd9c681ad35a359b1b33606cd8d8d9b0d669ac6d3686ad4d9b00ecc76175a3b0e70738b9c61b334d9c6c66a36b1b46cce71a399a0d6a9b46ccd8d5a0d99b1b46ad3668d66b00dd3a33a7463666cc1ba74674e8c6ccd980d9b85b3361cd68d8d9b1b06ce70b599b0d9ac6c6cd8d81b9c66c6ccd8373336359b00
  decide +kernel

theorem part_llllllrlrrrrlrllrlllll : start.l.l.l.l.l.l.r.l.r.r.r.r.l.r.l.l.r.l.l.l.l.l.ok :=
  Work.join start.l.l.l.l.l.l.r.l.r.r.r.r.l.r.l.l.r.l.l.l.l.l (by decide +kernel) part_llllllrlrrrrlrllrllllll part_llllllrlrrrrlrllrlllllr

theorem part_llllllrlrrrrlrllrllllrll : start.l.l.l.l.l.l.r.l.r.r.r.r.l.r.l.l.r.l.l.l.l.r.l.l.ok := by
  apply Work.checked _ 0x72b9d16e23666b4d9ad235b60e9b6039c72672d1cd3731b30dc35a6da3661b81e3c39e03c78574e8b9c4733698dd1b35ac0da6b4366ad8c73359b186d98db306b4d9b01b56b4369c6c36b35a1ad368d9b1ad0371b60d6b1b51acd68d99ab06d8db380dad361ccd86d69b0e673073a1ad5b0da71b0d6ad86b4e3583b1b603572e62d1cada6c6686d4e56d2d06cb4d65a356b30d5a9aad5a00
  decide +kernel

theorem part_llllllrlrrrrlrllrllllrlr : start.l.l.l.l.l.l.r.l.r.r.r.r.l.r.l.l.r.l.l.l.l.r.l.r.ok := by
  apply Work.checked _ 0x1ab5b1b36d06e0e5cdad0d83a69e63a46b46b396ce19e48d99a6b3639723666c60da9aba67481cf0dc0d95d33a636b51b5ac0d9b0735a38da6b4d686d81e4ce5b386372791b8e366c30dac6d986e36399b0e1b2d9b0e5b38366c6e1b3636c1cb6700d7931b938e5b386c0d9c6cd866ce3670c6d8e36c6c33671b3861ad35a3671b38366c6b61ad0d69ad1b38d9c1b36366c399a06b4d68d699b38d9c31ad633671b3860366ad46d86cd5a8db00
  decide +kernel

theorem part_llllllrlrrrrlrllrllllrl : start.l.l.l.l.l.l.r.l.r.r.r.r.l.r.l.l.r.l.l.l.l.r.l.ok :=
  Work.join start.l.l.l.l.l.l.r.l.r.r.r.r.l.r.l.l.r.l.l.l.l.r.l (by decide +kernel) part_llllllrlrrrrlrllrllllrll part_llllllrlrrrrlrllrllllrlr

theorem part_llllllrlrrrrlrllrllllrrl : start.l.l.l.l.l.l.r.l.r.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.ok := by
  apply Work.checked _ 0x6cec72672c763b30d9b398370d9c9ba3661b80d9b4d8d666b4d835a6d1b36366c35a6cd80ec7660d6c7646b35a365b4e0763b3603ad38769873366c6c399b3636074e86d68d99ad0dad1b33660ec7600f1a71bc34e1cd3a6c370e69d8d86e06b4d68da99c9ad934e90798d9b0ed386cd9b1b40e743b4d86cd9b075a6d0d99b3635b01cec0e9b476368738798d6c3cc6b660e7035a6b466b358d9ac39b1b06d9986cd9b30dac1b36366c3359ad1acd61cb436cd8c3666cda706d606b4d8cd69c6c8d6b0d9b1ad0d69b19ad8d8d61ad61b35a35a00
  decide +kernel

theorem part_llllllrlrrrrlrllrllllrrrlll : start.l.l.l.l.l.l.r.l.r.r.r.r.l.r.l.l.r.l.l.l.l.r.r.r.l.l.l.ok := by
  apply Work.checked _ 0x6f0b64d68e9b46cd866d368d9b4361ad9c60d6c9d1b33670cda6c6d3618d72d20e71ce19b26b46cd8d9b0cd9b1b86c3573306b535a3671b3866cd8d9c31ad640
  decide +kernel

theorem part_llllllrlrrrrlrllrllllrrrllrl : start.l.l.l.l.l.l.r.l.r.r.r.r.l.r.l.l.r.l.l.l.l.r.r.r.l.l.r.l.ok := by
  apply Work.checked _ 0x1b336698d6cc35b1ad86cd683666cc6b46cda366c0d9ad1b361ce3706cd8db0dc60d9acd98d686cd6b1ad06b58d68d9b1b435a6d1b6380d9b1cd86ccd986b6368db1b41b34db0d99b30da6c6ce06b635b0d69ad0e71ce0d69ad86cda1ce3c06d33666cc6b358369c6ccd98d9ac0d66b1ad1b3635b06b358d6c366c6b600
  decide +kernel

theorem part_llllllrlrrrrlrllrllllrrrllrr : start.l.l.l.l.l.l.r.l.r.r.r.r.l.r.l.l.r.l.l.l.l.r.r.r.l.l.r.r.ok := by
  apply Work.checked _ 0x6b6370d699ad360db1b61ad8d6c0da6d1b335a1b6368da6d80d69ad86b4d686e706b4d68d9ad0e71ce0369b1b333670d99ccc1b4e3599b361acd6606b366359ac366c6cd8359b31ad61b368d9b00d99cd8d872db1b0738db1b0e66d381ad8d6c35b1ad835c8d6b1ad86b635ab0738e701acd68dc6c6ce37035a6b46cd8d8d66c6cd80d99b386b3661ce366c1b338d99b0d99ccd835a6b46d35a00
  decide +kernel

theorem part_llllllrlrrrrlrllrllllrrrllr : start.l.l.l.l.l.l.r.l.r.r.r.r.l.r.l.l.r.l.l.l.l.r.r.r.l.l.r.ok :=
  Work.join start.l.l.l.l.l.l.r.l.r.r.r.r.l.r.l.l.r.l.l.l.l.r.r.r.l.l.r (by decide +kernel) part_llllllrlrrrrlrllrllllrrrllrl part_llllllrlrrrrlrllrllllrrrllrr

theorem part_llllllrlrrrrlrllrllllrrrll : start.l.l.l.l.l.l.r.l.r.r.r.r.l.r.l.l.r.l.l.l.l.r.r.r.l.l.ok :=
  Work.join start.l.l.l.l.l.l.r.l.r.r.r.r.l.r.l.l.r.l.l.l.l.r.r.r.l.l (by decide +kernel) part_llllllrlrrrrlrllrllllrrrlll part_llllllrlrrrrlrllrllllrrrllr

theorem part_llllllrlrrrrlrllrllllrrrlr : start.l.l.l.l.l.l.r.l.r.r.r.r.l.r.l.l.r.l.l.l.l.r.r.r.l.r.ok := by
  apply Work.checked _ 0x74b9c71ad339c1cd69ad036d9b04d6cd59acd606d36b430db670ed21f226b6d1b59c0d9d684399b31ad1cb66c1b33998d96cc35a6b46b4d681b66c2d9ad1b3586dc06d69ad0d6b358d6836c66b4d68e701b335a3c8e66c6ccd986d38da6c0ec5ad368d66c3c8366b5a1ccd66b1ad606d8b5ac6b46cd8035d26d1d92d6b3631a3a69d69340
  decide +kernel

theorem part_llllllrlrrrrlrllrllllrrrl : start.l.l.l.l.l.l.r.l.r.r.r.r.l.r.l.l.r.l.l.l.l.r.r.r.l.ok :=
  Work.join start.l.l.l.l.l.l.r.l.r.r.r.r.l.r.l.l.r.l.l.l.l.r.r.r.l (by decide +kernel) part_llllllrlrrrrlrllrllllrrrll part_llllllrlrrrrlrllrllllrrrlr

theorem part_llllllrlrrrrlrllrllllrrrr : start.l.l.l.l.l.l.r.l.r.r.r.r.l.r.l.l.r.l.l.l.l.r.r.r.r.ok := by
  apply Work.checked _ 0x1bb670376c0b66ce399b06cd99b1b33981d8f3073a3a72d983b1d9c037931bace1a1ad1e4cdb2790ece16d3636c6d0c36746b6396ce06b35a2d99b1acd61d035ad1ae93a672d9c203ad9c1d730756b43ab6816cd66c6ccd60d9b38d6c0ecc7983a72d9c1d3730759b0ecd806e70d8dc9b0d9c6ce361b33946ce35a6d0d9c72c0d69e4ce5c9e40dc9b1cc6d36369c339c7261ab63666ce0d672d83666cc6cd61ce39c1acd635b0e7181ae54d6a3a66ccd9c31d33671b38600
  decide +kernel

theorem part_llllllrlrrrrlrllrllllrrr : start.l.l.l.l.l.l.r.l.r.r.r.r.l.r.l.l.r.l.l.l.l.r.r.r.ok :=
  Work.join start.l.l.l.l.l.l.r.l.r.r.r.r.l.r.l.l.r.l.l.l.l.r.r.r (by decide +kernel) part_llllllrlrrrrlrllrllllrrrl part_llllllrlrrrrlrllrllllrrrr

theorem part_llllllrlrrrrlrllrllllrr : start.l.l.l.l.l.l.r.l.r.r.r.r.l.r.l.l.r.l.l.l.l.r.r.ok :=
  Work.join start.l.l.l.l.l.l.r.l.r.r.r.r.l.r.l.l.r.l.l.l.l.r.r (by decide +kernel) part_llllllrlrrrrlrllrllllrrl part_llllllrlrrrrlrllrllllrrr

theorem part_llllllrlrrrrlrllrllllr : start.l.l.l.l.l.l.r.l.r.r.r.r.l.r.l.l.r.l.l.l.l.r.ok :=
  Work.join start.l.l.l.l.l.l.r.l.r.r.r.r.l.r.l.l.r.l.l.l.l.r (by decide +kernel) part_llllllrlrrrrlrllrllllrl part_llllllrlrrrrlrllrllllrr

theorem part_llllllrlrrrrlrllrllll : start.l.l.l.l.l.l.r.l.r.r.r.r.l.r.l.l.r.l.l.l.l.ok :=
  Work.join start.l.l.l.l.l.l.r.l.r.r.r.r.l.r.l.l.r.l.l.l.l (by decide +kernel) part_llllllrlrrrrlrllrlllll part_llllllrlrrrrlrllrllllr

theorem part_llllllrlrrrrlrllrlllrl : start.l.l.l.l.l.l.r.l.r.r.r.r.l.r.l.l.r.l.l.l.r.l.ok := by
  apply Work.checked _ 0x1b6cc6da61c74da3b1b660e7073a336731836da70dcc363cc6b5a70798d6d381ce0e9d19ce39c303b1d8396e26b474dcc35b31b35a6c0e74371ac6da3666b074ec0dc5ce274da38da6b46e01b8b9d135b88db4e1b69c1ccd9b1b0da66cd635a074e86b5b0d69b1b38d8366b3586b4da366c6b036cc6da60738ba744db1ad86e1ad399a39d0075a70eb93680
  decide +kernel

theorem part_llllllrlrrrrlrllrlllrr : start.l.l.l.l.l.l.r.l.r.r.r.r.l.r.l.l.r.l.l.l.r.r.ok := by
  apply Work.checked _ 0x1b726ce5cc6cce6606ec1cd366d1b8ce667380ddc06d69b435ad98d6839c3b31ad66c1d69b0e673398d9b01cec036cd99ad31b336660d9b33598d5b303b1e60d69b46d370dc39c71b1b4e701ad368d67386b6707333635a7380769b43ad3680d6b6635a1ad6a6d074e875c9b4369c6ccd9b0d9cc0eb4da1ce3666cd86b580f31e600ec760ee2e711aeb1b660db6c0e78366ad61ad363666c6b35a07636cc1ccdac6d90dc6d6c01e7178f08eb61b339b86c1d96c36c6c6b4d9b0db01b5a6b436cb635b2073b90ed61d6cc06b4d68d9b1b61ad8d9b035cc6b46ccd8d9b0d96c6cd80dad386d69b03666b1b2da706ccd6c3671b363606b5a6b43672d8d6801e5e272f10f38bb1d84d973880
  decide +kernel

theorem part_llllllrlrrrrlrllrlllr : start.l.l.l.l.l.l.r.l.r.r.r.r.l.r.l.l.r.l.l.l.r.ok :=
  Work.join start.l.l.l.l.l.l.r.l.r.r.r.r.l.r.l.l.r.l.l.l.r (by decide +kernel) part_llllllrlrrrrlrllrlllrl part_llllllrlrrrrlrllrlllrr

theorem part_llllllrlrrrrlrllrlll : start.l.l.l.l.l.l.r.l.r.r.r.r.l.r.l.l.r.l.l.l.ok :=
  Work.join start.l.l.l.l.l.l.r.l.r.r.r.r.l.r.l.l.r.l.l.l (by decide +kernel) part_llllllrlrrrrlrllrllll part_llllllrlrrrrlrllrlllr

theorem part_llllllrlrrrrlrllrllr : start.l.l.l.l.l.l.r.l.r.r.r.r.l.r.l.l.r.l.l.r.ok := by
  apply Work.checked _ 0x1b736d1c6b9a380f0dd68db61e1e3c07b0372e4d721b9d866ce70e1b8cda6073b073396731ad35b035a6d1ce8db0e35cd1b8396c9b336c603c76700edd60f0e7074ba4d86ec2b53d15a86e6b435ac1cae4d91cb4d7235a66ccd8e9c6e039d85b8c6e2dc61ae635ad239b61ad60da6b60e6c6c6e1acd98e6d0da6d8036d686dc66e31b2e40d6b1d91ccb666c3666e381bac37336399b00d69ad1cce6366c1b389b8d9ac39d0d9b361cec0db31b586d98db039b46e1b368dc1b6370db1b03c9d91bc85ad4dac3a6d0e9d1b806d68d64db19b631b33661d8e3a70cd99b8e1cce601b4b99b1b382d731cec1b87936c3741ad6370db0da71b81b32dc71b20db361a9cb9399cc35a6cd83a71b86738d8d9b000
  decide +kernel

theorem part_llllllrlrrrrlrllrll : start.l.l.l.l.l.l.r.l.r.r.r.r.l.r.l.l.r.l.l.ok :=
  Work.join start.l.l.l.l.l.l.r.l.r.r.r.r.l.r.l.l.r.l.l (by decide +kernel) part_llllllrlrrrrlrllrlll part_llllllrlrrrrlrllrllr

theorem part_llllllrlrrrrlrllrlrlllll : start.l.l.l.l.l.l.r.l.r.r.r.r.l.r.l.l.r.l.r.l.l.l.l.l.ok := by
  apply Work.checked _ 0x1b8cdb1b0cd9c6ce18e99d386738f0c369ad35a1b86cd6b436c1b38d91b36b4370d9b1b839721ad335cb49ad4366b4366b4d61b60d9c72366b4d5a1cd86b58db0738e40
  decide +kernel

theorem part_llllllrlrrrrlrllrlrllllr : start.l.l.l.l.l.l.r.l.r.r.r.r.l.r.l.l.r.l.r.l.l.l.l.r.ok := by
  apply Work.checked _ 0x1b365a6b436d435ab4c6d60e71ce0db1b86d8d86c3a7473869ce330d9c6cd8672e631ce39c339c6e186b4d8d9c6b0d9b1b1cb435a6c6ce3706cd8db0e71b01d2d3725b235a66ccd8c6b58d68d9c6ce181acccd998d999b235a9ad1cce4e5a0d69ab46ad4d966ca06cd5ad0db0d6ad1b81cb4d968d71b19b26cd8d8d8d998356a72d2d39c6c66c83566ad1b335a6c1ab5359ab40dc6c6d8d81b2d4d4d9c738c6cd8d8d86cce660d96a6a6b636366c6e1a3667333035a66b358d686b4cd5a9ad036ac6d874e0d59b8e336635686ace71b866c9b2d06b56635ab4d41d38e700
  decide +kernel

theorem part_llllllrlrrrrlrllrlrllll : start.l.l.l.l.l.l.r.l.r.r.r.r.l.r.l.l.r.l.r.l.l.l.l.ok :=
  Work.join start.l.l.l.l.l.l.r.l.r.r.r.r.l.r.l.l.r.l.r.l.l.l.l (by decide +kernel) part_llllllrlrrrrlrllrlrlllll part_llllllrlrrrrlrllrlrllllr

theorem part_llllllrlrrrrlrllrlrlllr : start.l.l.l.l.l.l.r.l.r.r.r.r.l.r.l.l.r.l.r.l.l.l.r.ok := by
  apply Work.checked _ 0x1cb5ad35a1b60f30ea66d8dc18e5d8e1b1d38e9c360d6c72dce1b981ba1e4cdc93671cb9c30eb1b661b8e366c361d70e5b4e0db1b86b636c1ce39c035d31e4ce5b31b01b94ce6ae5a1b81cadae70668d5e2d0d5b2d1b9c334d9b1b361b1b70c1b5395cb9c3390371b81ad3731b91b360d73360e66c9ad1d8dcc36c71b4db06c39b1ce39c341ccd396d386b46e636036b4d1d1b5a636c0d59ce39c3364e5ce19b21ab373866c9b933641ab39c73869b31b3364356738e70cd98d99b206d8db0da6d00f319b98e1cb6d1c3c8da99cda8dc1c8ec5b35b0e1b986d69ae4363672d2d365a1b60e66ce00
  decide +kernel

theorem part_llllllrlrrrrlrllrlrlll : start.l.l.l.l.l.l.r.l.r.r.r.r.l.r.l.l.r.l.r.l.l.l.ok :=
  Work.join start.l.l.l.l.l.l.r.l.r.r.r.r.l.r.l.l.r.l.r.l.l.l (by decide +kernel) part_llllllrlrrrrlrllrlrllll part_llllllrlrrrrlrllrlrlllr

theorem part_llllllrlrrrrlrllrlrllrllll : start.l.l.l.l.l.l.r.l.r.r.r.r.l.r.l.l.r.l.r.l.l.r.l.l.l.l.ok := by
  apply Work.checked _ 0x1b4da366c6cdc1ae6366c0da746b635cc36c7380ed38769c0d99b2d86ce366c6c1b363666b0db1b1ad8dc06cd6c6b4366ccd8d6cc03b4e1ccd6c6d0798e66d8e074ec1b359ad0d6cc6d1b363668366cc6b66368d9b1ce036d386b5a700ec6e473873666b0e6b606ce706b3635a358db31ae60e99b1acd606e38dc6c39c7383966399ce1e31ac35a6b46cd8d6c1b363670e71b06b6368d66b86b60da6c738738f00db26b466d396346b4d8d66b0d6366c6c6ce367072d3940e6c6c6b1a6cd31b3364d968e66cc6b41ab33598d666a66b3364d00
  decide +kernel

theorem part_llllllrlrrrrlrllrlrllrlllr : start.l.l.l.l.l.l.r.l.r.r.r.r.l.r.l.l.r.l.r.l.l.r.l.l.l.r.ok := by
  apply Work.checked _ 0x73366c6d360da71acdc35a6b603b1e60dac6b6706cd68d99ad3606d70d6b3680ec6b698798d9ad8d81ce86b5b0da71acc366b361ad368d9b1b0369b980e99d8f21b68e6b581b361b38d8d66c6d436c6d98366c6cd81cb66368d3671b361cce706c35c6b31ad31acd8d9b1b0d9c6b1cb40d674cc72d4cd99ab46c0d99a69ad8d366361acd635a6b41acd98d666ad300
  decide +kernel

theorem part_llllllrlrrrrlrllrlrllrlll : start.l.l.l.l.l.l.r.l.r.r.r.r.l.r.l.l.r.l.r.l.l.r.l.l.l.ok :=
  Work.join start.l.l.l.l.l.l.r.l.r.r.r.r.l.r.l.l.r.l.r.l.l.r.l.l.l (by decide +kernel) part_llllllrlrrrrlrllrlrllrllll part_llllllrlrrrrlrllrlrllrlllr

theorem part_llllllrlrrrrlrllrlrllrllrl : start.l.l.l.l.l.l.r.l.r.r.r.r.l.r.l.l.r.l.r.l.l.r.l.l.r.l.ok := by
  apply Work.checked _ 0x1aad96d70d86ccec60d73347586b5b26366c839c6b31ad46cd8d99b360da6c74e39c0e71b3a1ccd81b938e6399b6361cb9986e70da07333364cda71d38dc1b370db0dc61ad371983666c99b38d5b0e71cc36c6d86cd86c3669ce33406b65a6a35ad350d6ad31ad580
  decide +kernel

theorem part_llllllrlrrrrlrllrlrllrllrr : start.l.l.l.l.l.l.r.l.r.r.r.r.l.r.l.l.r.l.r.l.l.r.l.l.r.r.ok := by
  apply Work.checked _ 0x1ce2b6b1ad9c1b637306d9b436b35a074e3a70e7680d69b3a61b86b4d68d9cb49b3399c9835b46b603a791cb670c76372399b361c1b3359b0d9c6ccd0d9b1b3366c1ad36366c6ce01e4e36cc70db31b1ad9b0dca07336366c3963671b18da6c6cda1b1ce39c30da71b3636c1ad8e3661b4da366c6cd835b1b4738d80e5b38672d31ccd9c34e5a61b35a365a366c6b61a3666cb61b33986e370d9b0d806d4e5a6b92d0d9b50d9ab4d9686cda80
  decide +kernel

theorem part_llllllrlrrrrlrllrlrllrllr : start.l.l.l.l.l.l.r.l.r.r.r.r.l.r.l.l.r.l.r.l.l.r.l.l.r.ok :=
  Work.join start.l.l.l.l.l.l.r.l.r.r.r.r.l.r.l.l.r.l.r.l.l.r.l.l.r (by decide +kernel) part_llllllrlrrrrlrllrlrllrllrl part_llllllrlrrrrlrllrlrllrllrr

theorem part_llllllrlrrrrlrllrlrllrll : start.l.l.l.l.l.l.r.l.r.r.r.r.l.r.l.l.r.l.r.l.l.r.l.l.ok :=
  Work.join start.l.l.l.l.l.l.r.l.r.r.r.r.l.r.l.l.r.l.r.l.l.r.l.l (by decide +kernel) part_llllllrlrrrrlrllrlrllrlll part_llllllrlrrrrlrllrlrllrllr

theorem part_llllllrlrrrrlrllrlrllrlrll : start.l.l.l.l.l.l.r.l.r.r.r.r.l.r.l.l.r.l.r.l.l.r.l.r.l.l.ok := by
  apply Work.checked _ 0x1b399b38d9c1b35a1e63b06cda39c6ce0dc6c36b4da1b6701d368da39c36c733986d61b98e80dcc6e61b1b39c6b58da0d7335b1b03b1d074e8cdb3986d6c1ce06d363718d99b0d999b235b4e1cce61b66399b0359ad86b61ce31b36370d873a38d3661ce366c6d835b1b46cd8d8399cd8d86d8e37180d69b1ab1b4d8e61b38d3998d5a35cc72d1ad35a00
  decide +kernel

theorem part_llllllrlrrrrlrllrlrllrlrlr : start.l.l.l.l.l.l.r.l.r.r.r.r.l.r.l.l.r.l.r.l.l.r.l.r.l.r.ok := by
  apply Work.checked _ 0x6ce66ccd8da6d073359b61b4db01e63cc1ad8d99acd8366d1b38d66c0db386d69b01e636cc3cc6b660e7436cc733661b66c399b36341d36c03731b986e1b99ad3835b4e35b1b40e741ce8cdad1b5c86e06b4d8d9c6c3666b0d69b46cd8d86d8e371c0dad38733661ad6c6c399b4c0d9b1ad872d1ae3631ccdc35b0e71ce0d9b1b46c1b35b1b0d99b30e66cd8d686b4d8d9b1b00d69b1ccd35a1ccda6c1b334d6369c6cc6b43666d35a00
  decide +kernel

theorem part_llllllrlrrrrlrllrlrllrlrl : start.l.l.l.l.l.l.r.l.r.r.r.r.l.r.l.l.r.l.r.l.l.r.l.r.l.ok :=
  Work.join start.l.l.l.l.l.l.r.l.r.r.r.r.l.r.l.l.r.l.r.l.l.r.l.r.l (by decide +kernel) part_llllllrlrrrrlrllrlrllrlrll part_llllllrlrrrrlrllrlrllrlrlr

theorem part_llllllrlrrrrlrllrlrllrlrrl : start.l.l.l.l.l.l.r.l.r.r.r.r.l.r.l.l.r.l.r.l.l.r.l.r.r.l.ok := by
  apply Work.checked _ 0x1b8cec74399e383699cc6b62f31c0da66d8d8d986b366c6c1ad66a635b3364c0d71b1b8cc6cb51b69c399b3836c6cd06d3639c698d6a371ce35b06b6368e71b81b36371b1b01acd4cf31b46d0d999b266b718e66c369ac06b666a6a35b335350d6b4c6b56980
  decide +kernel

theorem part_llllllrlrrrrlrllrlrllrlrrr : start.l.l.l.l.l.l.r.l.r.r.r.r.l.r.l.l.r.l.r.l.l.r.l.r.r.r.ok := by
  apply Work.checked _ 0x6dac36d83b1d83d1e1e8f6036d3686d9c1d3a1ce366c6cdc0e673360f31e700e71cb9c31b3646ce35b0d6ce1ce39c0d99ad86e4d81b938e70db31b51ad9c36c06e3634dc66365a399b36361b4e3661b363671a0dcc672c9cb46cda399a366c6c68d6c6c738dc340366d1b3639b06cd8d8d9c1b3a39c6e0d9b1b1b06d69b4399ad8e0dad3687336c701b5b0e5b38366c6cd86d0dae1cb9c1b36366c360d9b335b06b4da3671b06e366c6cd835b1ad1b36366c01ccd98d68e66c6b43731b46e635a0d6c6d1ce361b4e361ad8da36371c6c1ad69c399cc366b6361b4e36601b2d35a366c6d86c6b31ce370d8d718356b47339c33939c73866c8365a6a7334d63999ac1ab536666a6e333500
  decide +kernel

theorem part_llllllrlrrrrlrllrlrllrlrr : start.l.l.l.l.l.l.r.l.r.r.r.r.l.r.l.l.r.l.r.l.l.r.l.r.r.ok :=
  Work.join start.l.l.l.l.l.l.r.l.r.r.r.r.l.r.l.l.r.l.r.l.l.r.l.r.r (by decide +kernel) part_llllllrlrrrrlrllrlrllrlrrl part_llllllrlrrrrlrllrlrllrlrrr

theorem part_llllllrlrrrrlrllrlrllrlr : start.l.l.l.l.l.l.r.l.r.r.r.r.l.r.l.l.r.l.r.l.l.r.l.r.ok :=
  Work.join start.l.l.l.l.l.l.r.l.r.r.r.r.l.r.l.l.r.l.r.l.l.r.l.r (by decide +kernel) part_llllllrlrrrrlrllrlrllrlrl part_llllllrlrrrrlrllrlrllrlrr

theorem part_llllllrlrrrrlrllrlrllrl : start.l.l.l.l.l.l.r.l.r.r.r.r.l.r.l.l.r.l.r.l.l.r.l.ok :=
  Work.join start.l.l.l.l.l.l.r.l.r.r.r.r.l.r.l.l.r.l.r.l.l.r.l (by decide +kernel) part_llllllrlrrrrlrllrlrllrll part_llllllrlrrrrlrllrlrllrlr

theorem part_llllllrlrrrrlrllrlrllrrl : start.l.l.l.l.l.l.r.l.r.r.r.r.l.r.l.l.r.l.r.l.l.r.r.l.ok := by
  apply Work.checked _ 0x1d6c738e9e41b60e5b56b4383b34e9b91ce0dce072dad35a1e03cdb30e9ad9c0ee1d6d0371cf406d35d38370d727335c9872d9c36a3671b3361b4cd97206b4d79301e9ccdc6c1d35b4e0756b43ab5a07c8f983d987b3600d9b1d9c3730f386e701b70793a39738639c6b9c30db1b1b3639c1ad8e3671ce06e6370d9b1b37036c6c6d38e700e67931b66372396e3872d9800
  decide +kernel

theorem part_llllllrlrrrrlrllrlrllrrrll : start.l.l.l.l.l.l.r.l.r.r.r.r.l.r.l.l.r.l.r.l.l.r.r.r.l.l.ok := by
  apply Work.checked _ 0x1dae0ed839c3d1e1e3c0db4da1b69c1ce1e366c6ccd9839b38d5ac0f4e1e60399b636872e586e70da1b36365ccc35b1b61ad8db0d9b5035b1ad986d368da71ce01b98dc8d9b0d9c6cdc3706ce35b31b81ccdb1b439c6d8da01b36399b4da0db1b9835a6b61b368738e706d368e6c360db3358d6cc1b5b1ad41ad98da35a6b61b360d6a6d1b368d9b00db386e706e4d86d8d8da6d8363a71ce1b06b68db1b1b3639b03599b4e706ccd986d8db0db1b6035b46d38d66d06ccd9cc356cc369b46ce800
  decide +kernel

theorem part_llllllrlrrrrlrllrlrllrrrlr : start.l.l.l.l.l.l.r.l.r.r.r.r.l.r.l.l.r.l.r.l.l.r.r.r.l.r.ok := by
  apply Work.checked _ 0x7ac3b5b039c3c7a1e3c0dad3686d6c6d07387359cb60e6cd8d99cc0ec7980f2749ccdb1b0e673306d68f31366c6ccd986b9370d9b1b86cd806b72790e99cb71b0d6b63806cd68d99b36370366b46d38d6c6d80d69ad1ad35a1b9c1b3636730d69ad83a71b4da0372d8d721b719cc6b6606b4da359b46cd835b31b46b4d6c366b4036cc6e61ad9c396ce074cd9c335b1b1ad8da1b906e3973360e5b1ad86e70356d1b8e3666c1b339c399b30dc6c6cd800
  decide +kernel

theorem part_llllllrlrrrrlrllrlrllrrrl : start.l.l.l.l.l.l.r.l.r.r.r.r.l.r.l.l.r.l.r.l.l.r.r.r.l.ok :=
  Work.join start.l.l.l.l.l.l.r.l.r.r.r.r.l.r.l.l.r.l.r.l.l.r.r.r.l (by decide +kernel) part_llllllrlrrrrlrllrlrllrrrll part_llllllrlrrrrlrllrlrllrrrlr
