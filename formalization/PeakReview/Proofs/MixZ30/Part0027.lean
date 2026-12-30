module

public import PeakReview.Proofs.MixZ30.Part0026

/-! Mixed root zero, proposed leaf ranks 28095330 through 28117495. Every instruction is checked by kernel reduction. -/

@[expose] public section

namespace StatePeaks.Proof.Mesh.Fast.M0

set_option maxHeartbeats 40000000
set_option maxRecDepth 32768

theorem part_lrrrrllrrlrllrlllrrrll : start.l.r.r.r.r.l.l.r.r.l.r.l.l.r.l.l.l.r.r.r.l.l.ok := by
  apply Work.checked _ 0x1cb396366c5b3626cd63366c46cd8d9b06b4b64d9b19b362366c6cd81ccb5359c5b3236b0d65b26cd8b66c46b36680d966cb46b62d9366c5ce235a6b358365b26ccb646ad4d66b0355b32e51d1b2d4d9c5ac8dad00d9b363366c636c6b60db1b61d8ec0d99b331b361b6368e760359ad19ad35a31b3536366b46c1b36369b41b363366c6359b1b3630da6c6d36806cd99b31b33661cd363b1d81b3366366b0d99b31d8ec06b4d68cd671366b469b3968c35a6d360d9b16cd89b358cd9ad186cd8da6d0036746cb6c4e86b4da5ad89c1b6c4ecd8c3726d90d9b363366c6396c80
  decide +kernel

theorem part_lrrrrllrrlrllrlllrrrlr : start.l.r.r.r.r.l.l.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.ok := by
  apply Work.checked _ 0x1ab58d665b326b4d68cd9ad186b6686cd8b671366b466cd68c35a6cd81d5a8b55ad32e94740d6a6acd69723b0d99726cd8b646b66839756a20d9b4da36369b46c35ad1b360da6d1d3b0366c6c6d3631b6366c1b4da3b1d80d699a6b4cc6ce8d8d9d1b06cd61ad3a335a746366b46c6cd68d8359b3601b3669b31b36366c1b34ec741b3366366c6cd8369b1d8ec074ad4da7469b4e3436c35c999b4c9ad35a34d69ad186cd9a00e5e49e91d93b62370dcb6c4c0
  decide +kernel

theorem part_lrrrrllrrlrllrlllrrrl : start.l.r.r.r.r.l.l.r.r.l.r.l.l.r.l.l.l.r.r.r.l.ok :=
  Work.join start.l.r.r.r.r.l.l.r.r.l.r.l.l.r.l.l.l.r.r.r.l (by decide +kernel) part_lrrrrllrrlrllrlllrrrll part_lrrrrllrrlrllrlllrrrlr

theorem part_lrrrrllrrlrllrlllrrrrl : start.l.r.r.r.r.l.l.r.r.l.r.l.l.r.l.l.l.r.r.r.r.l.ok := by
  apply Work.checked _ 0x75a738e7079c7381b2d359b0d99b31ce0d67386ccd98e700f9c7383ce39c0d9cc6ccd98e706cd8d99b31ce00ebc7873c0f38e7039c78e1d8ec3c760738e70e71ce01f8e8ec741e71d8e0738e9c3b1c763b0366c738ec76003738e70e39c7386c366c66cd8c1e71ce1b1ce39c361b3633673860766c63b3630ecd8c766c60f38e70d8e71ce1b0d9ce19ce39c300
  decide +kernel

theorem part_lrrrrllrrlrllrlllrrrrr : start.l.r.r.r.r.l.l.r.r.l.r.l.l.r.l.l.l.r.r.r.r.r.ok := by
  apply Work.checked _ 0x799cc7638ec7606cd8e71d8ec06ccd3666c399b1d8e83666a6ccd86ccd98ec7600ecd39c763b035a738e70359ce1b34e9d06b398e6731ce00f3398ed1d8763b40d9a763b0f1d80ec761d8ec1d8ec3b1d981e38ec760ec761d8ec01d5d8ec3b387607b1d8763b01d8e3b1d0ec761d98eb039c7638763b0ec760036cd8cd9ce18db16cd8c1d9ce19ce39c386d8b66c41d9b18ecd8c3b3631d9b183ce39c38e71ce1b0d9b19b36300
  decide +kernel

theorem part_lrrrrllrrlrllrlllrrrr : start.l.r.r.r.r.l.l.r.r.l.r.l.l.r.l.l.l.r.r.r.r.ok :=
  Work.join start.l.r.r.r.r.l.l.r.r.l.r.l.l.r.l.l.l.r.r.r.r (by decide +kernel) part_lrrrrllrrlrllrlllrrrrl part_lrrrrllrrlrllrlllrrrrr

theorem part_lrrrrllrrlrllrlllrrr : start.l.r.r.r.r.l.l.r.r.l.r.l.l.r.l.l.l.r.r.r.ok :=
  Work.join start.l.r.r.r.r.l.l.r.r.l.r.l.l.r.l.l.l.r.r.r (by decide +kernel) part_lrrrrllrrlrllrlllrrrl part_lrrrrllrrlrllrlllrrrr

theorem part_lrrrrllrrlrllrlllrr : start.l.r.r.r.r.l.l.r.r.l.r.l.l.r.l.l.l.r.r.ok :=
  Work.join start.l.r.r.r.r.l.l.r.r.l.r.l.l.r.l.l.l.r.r (by decide +kernel) part_lrrrrllrrlrllrlllrrl part_lrrrrllrrlrllrlllrrr

theorem part_lrrrrllrrlrllrlllr : start.l.r.r.r.r.l.l.r.r.l.r.l.l.r.l.l.l.r.ok :=
  Work.join start.l.r.r.r.r.l.l.r.r.l.r.l.l.r.l.l.l.r (by decide +kernel) part_lrrrrllrrlrllrlllrl part_lrrrrllrrlrllrlllrr

theorem part_lrrrrllrrlrllrlll : start.l.r.r.r.r.l.l.r.r.l.r.l.l.r.l.l.l.ok :=
  Work.join start.l.r.r.r.r.l.l.r.r.l.r.l.l.r.l.l.l (by decide +kernel) part_lrrrrllrrlrllrllll part_lrrrrllrrlrllrlllr

theorem part_lrrrrllrrlrllrllrl : start.l.r.r.r.r.l.l.r.r.l.r.l.l.r.l.l.r.l.ok := by
  apply Work.checked _ 0x1fa71d30ead07a91f33449e71a738e46ccd98d69b4366c6cd86d8db06cd8d9b0db1b606d81ad3671d3a1ce362db1b6136699b38c06b4d9ce1b636c39c36c6d8738383b398ec7617389ce339c40738e4e668f3879879c3ce06cd3668d9b0d9a738e700d5d8ec3a74366c6cd879c3ce00f63a3ce1e43671ce1b361b399b01e9c731b34d98f31d8003e9c7317671b31b635b03b38d9a35c6b803d66a3b3363669c0eb4d673803d3d8ec3cc7980d5e9d1d3a01eb353cc761e70f380771d1d3a003ecd1e71b1ce2707669ab356078ecd81e672738ad9b340ee38f4740f5a1d9cc01f99ce0ece607b361d681f4e3cc741e67303d9c8ea00
  decide +kernel

theorem part_lrrrrllrrlrllrllrr : start.l.r.r.r.r.l.l.r.r.l.r.l.l.r.l.l.r.r.ok := by
  apply Work.checked _ 0x1f66c3ad07ad11ecd87508fad90f666c82d93acd968735b3611d9b343ab65a81db0f48ed87a81e716a738b435cb1ccd8d9b0d9b1b38738e7023b36366c1b4d9b16b2738e70b9c6c40ecd873666c738e70e7047666cd0ecb539c5b2003ecd868bd6893d66b1ad365b20ecd9a35a6cb407b3636ad075a6d601dace639c5ce26ce2f1c41d9a6cd1ce2e64d96c80f66c732d39c5a83ad359ac003e673d073875b0eb6623ad1d9ac0f4c75b007e743ad07c61eb4d66c1d9b03d6c3b400
  decide +kernel

theorem part_lrrrrllrrlrllrllr : start.l.r.r.r.r.l.l.r.r.l.r.l.l.r.l.l.r.ok :=
  Work.join start.l.r.r.r.r.l.l.r.r.l.r.l.l.r.l.l.r (by decide +kernel) part_lrrrrllrrlrllrllrl part_lrrrrllrrlrllrllrr

theorem part_lrrrrllrrlrllrll : start.l.r.r.r.r.l.l.r.r.l.r.l.l.r.l.l.ok :=
  Work.join start.l.r.r.r.r.l.l.r.r.l.r.l.l.r.l.l (by decide +kernel) part_lrrrrllrrlrllrlll part_lrrrrllrrlrllrllr

theorem part_lrrrrllrrlrllrlrllll : start.l.r.r.r.r.l.l.r.r.l.r.l.l.r.l.r.l.l.l.l.ok := by
  apply Work.checked _ 0x6cd8d9b0f51da1e37506e3703a56a6b5b13a33a6435b1b61cf0738d87339c366c39ab5a1d35b035b1ad1cf01b52d66b463c8b5d264d66c66b4d68d874b59ac619b4b59ac63748c0e5a6e8e3661d26e38d98dd46d5ad074dd21ce360d56e4cb940
  decide +kernel

theorem part_lrrrrllrrlrllrlrlllrl : start.l.r.r.r.r.l.l.r.r.l.r.l.l.r.l.r.l.l.l.r.l.ok := by
  apply Work.checked _ 0x1b4dd23637470d6c6b589ad8d66e3446d4d356b47486d39ad88d6d0356d4ce44e6d686dad06f21ea3c361b358d96a6cb6435b1ad365b20db1ad689b6366cd843a6b4d9686d8d69b2d073a4e9ad6206b92ba535ac5b35a386b919d2d6b463a20
  decide +kernel

theorem part_lrrrrllrrlrllrlrlllrr : start.l.r.r.r.r.l.l.r.r.l.r.l.l.r.l.r.l.l.l.r.r.ok := by
  apply Work.checked _ 0x7356b4369b360dab5a1cd69ad03d46e878f50366c6b4d686cd8e66cc1ad8d969b2d90d9b1b2d365b20735a6b4366cd839ab5a1d35a6b4035ac5ad35a386ba466b6b44e89acd8cd69ad1b0da5acd630cd6c5ad358c6b6918399b386cd87356b439b606ce70d9b0db5a1ba06cd8dc6e0e6738366c6cb4e5b21b36366cd80d9c6ce1b3986b635a6b435b1b39806b4d68d8d69ad1b0db16b58c335a6b471ad35a3872dac4635a6b46c6b4d68db06b4d68cd69ad1b06c6b4d68d8d69ad1b0d9b19ad35a360d80
  decide +kernel

theorem part_lrrrrllrrlrllrlrlllr : start.l.r.r.r.r.l.l.r.r.l.r.l.l.r.l.r.l.l.l.r.ok :=
  Work.join start.l.r.r.r.r.l.l.r.r.l.r.l.l.r.l.r.l.l.l.r (by decide +kernel) part_lrrrrllrrlrllrlrlllrl part_lrrrrllrrlrllrlrlllrr

theorem part_lrrrrllrrlrllrlrlll : start.l.r.r.r.r.l.l.r.r.l.r.l.l.r.l.r.l.l.l.ok :=
  Work.join start.l.r.r.r.r.l.l.r.r.l.r.l.l.r.l.r.l.l.l (by decide +kernel) part_lrrrrllrrlrllrlrllll part_lrrrrllrrlrllrlrlllr

theorem part_lrrrrllrrlrllrlrllr : start.l.r.r.r.r.l.l.r.r.l.r.l.l.r.l.r.l.l.r.ok := by
  apply Work.checked _ 0x6b34f1e1cf06cd836b92ba50d9a6d8da39c3a71b072ada96d68c745cb9320f2d16b666c8e0d6ce361d51b3669b0ee4ae50768cba90
  decide +kernel

theorem part_lrrrrllrrlrllrlrll : start.l.r.r.r.r.l.l.r.r.l.r.l.l.r.l.r.l.l.ok :=
  Work.join start.l.r.r.r.r.l.l.r.r.l.r.l.l.r.l.r.l.l (by decide +kernel) part_lrrrrllrrlrllrlrlll part_lrrrrllrrlrllrlrllr

theorem part_lrrrrllrrlrllrlrlrlll : start.l.r.r.r.r.l.l.r.r.l.r.l.l.r.l.r.l.r.l.l.l.ok := by
  apply Work.checked _ 0x1add19ab59ccd0dc1cad5a7186bc63a1d6733838ee38e6371b46b6075b037466b5cb438399d68f06b74603a5c9d33a435b2b66c6cd8d9c0dad60d95b36366c6cd81ad69b360365d1b361e58726ce8d68da6c356ccd60e740eb646e1d5b30d6d6074e335b31d61c83ce370d9b0e71b361b3701d9a6b41e71ce1b370738d9b0dc6e03ad335a63a747301ab66726b6368d9c0db4366c6738d8d9c366c6cd61cd8dc06b5a6b407666e30eb60ee339c61e669ccd80d6b96871ccb6669b8e3660dad801d3b48e37470e9d9b11ae874ed23580
  decide +kernel

theorem part_lrrrrllrrlrllrlrlrllr : start.l.r.r.r.r.l.l.r.r.l.r.l.l.r.l.r.l.r.l.l.r.ok := by
  apply Work.checked _ 0x1ed1d68e1e5b23b336475d301b8de075a3ac3ad1d9c60f1ec03a7591ae873a8d61ce35d0e69ce80f666c8ece3661d69d1ad3680eb351d9b1b360eb4d6366c6cd8039d5c873b338da700ecb476746d1b07568ecd6366c36701ecb0f6668079999ce34d1b362d9ce183b333999a3696ce6303a747593b8cc1da9ad6600
  decide +kernel

theorem part_lrrrrllrrlrllrlrlrll : start.l.r.r.r.r.l.l.r.r.l.r.l.l.r.l.r.l.r.l.l.ok :=
  Work.join start.l.r.r.r.r.l.l.r.r.l.r.l.l.r.l.r.l.r.l.l (by decide +kernel) part_lrrrrllrrlrllrlrlrlll part_lrrrrllrrlrllrlrlrllr

theorem part_lrrrrllrrlrllrlrlrlrlll : start.l.r.r.r.r.l.l.r.r.l.r.l.l.r.l.r.l.r.l.r.l.l.l.ok := by
  apply Work.checked _ 0x1d93b6235c3c9db11ac3b1798c72f11d93b3630d7640
  decide +kernel

theorem part_lrrrrllrrlrllrlrlrlrllrll : start.l.r.r.r.r.l.l.r.r.l.r.l.l.r.l.r.l.r.l.r.l.l.r.l.l.ok := by
  apply Work.checked _ 0x766c6cd86cd8d9b06b4d9a366c6cd80ecd8da0eb4d9a3669b360d9ac6b36681d9b1b40d96cd8d5a359ac6ad0d9a6b46cd8d66c06b69b06cb66c6cd86cd8d6c1ad35a3669b36035b4d80ecd8d9b0d9b1b360d9b1b361b36366c07674c6cd81d9c6cd8738d9c1b34d9b0d9b1b3603b35a6366c06e2d66b1ad1ad63a1b36356b0d9b1ad40dacd60d99b3635c3671b8366c6b361b36359b01ad69b3600
  decide +kernel

theorem part_lrrrrllrrlrllrlrlrlrllrlr : start.l.r.r.r.r.l.l.r.r.l.r.l.l.r.l.r.l.r.l.r.l.l.r.l.r.ok := by
  apply Work.checked _ 0x6cd8ce66c6cd86cd8d9b0d9c6ce035ad366c0d9b19b36366c399b31cce701ad9b1b36035a66d31acd9b07334d69b1b381b4ec1acd68d69b4366cd83666b1ce3639c6c0d9b1ad680d9b19b3636639c738738dc06b5a6cd81b36335a6c73398d9b035b34d9b01b4cd98d9b1b0d5b33660e70d69b46b4da1b4d8d686cd366c6cc1b636b00
  decide +kernel

theorem part_lrrrrllrrlrllrlrlrlrllrl : start.l.r.r.r.r.l.l.r.r.l.r.l.l.r.l.r.l.r.l.r.l.l.r.l.ok :=
  Work.join start.l.r.r.r.r.l.l.r.r.l.r.l.l.r.l.r.l.r.l.r.l.l.r.l (by decide +kernel) part_lrrrrllrrlrllrlrlrlrllrll part_lrrrrllrrlrllrlrlrlrllrlr

theorem part_lrrrrllrrlrllrlrlrlrllrr : start.l.r.r.r.r.l.l.r.r.l.r.l.l.r.l.r.l.r.l.r.l.l.r.r.ok := by
  apply Work.checked _ 0x1a
  decide +kernel

theorem part_lrrrrllrrlrllrlrlrlrllr : start.l.r.r.r.r.l.l.r.r.l.r.l.l.r.l.r.l.r.l.r.l.l.r.ok :=
  Work.join start.l.r.r.r.r.l.l.r.r.l.r.l.l.r.l.r.l.r.l.r.l.l.r (by decide +kernel) part_lrrrrllrrlrllrlrlrlrllrl part_lrrrrllrrlrllrlrlrlrllrr

theorem part_lrrrrllrrlrllrlrlrlrll : start.l.r.r.r.r.l.l.r.r.l.r.l.l.r.l.r.l.r.l.r.l.l.ok :=
  Work.join start.l.r.r.r.r.l.l.r.r.l.r.l.l.r.l.r.l.r.l.r.l.l (by decide +kernel) part_lrrrrllrrlrllrlrlrlrlll part_lrrrrllrrlrllrlrlrlrllr

theorem part_lrrrrllrrlrllrlrlrlrlr : start.l.r.r.r.r.l.l.r.r.l.r.l.l.r.l.r.l.r.l.r.l.r.ok := by
  apply Work.checked _ 0x1ad9c66ad4e398d6c6b51ad8e81b5a1b36339c6c6e361b36359ac366c6ad6035ad36681ad369c374b0cd96c9ad35a1ad35a66d307381acd6733438d9c66cce639b1b1b8e06d6b0369c672e4da70dcb0c1d9b1ad86b635a1ad35a35b1ad03b360ecd8d9b0d9b1b360d9b1ad86cd8d9b01d9a6c0d6b4ce935a746d3071b2d5ac6b46b58e86b635a35b1ad036b603ad8e8e635a6b46b4e81da1d9b1ad873636c1b36366c366c6b603acd81ad674b438d5ad4ce4d69b46b4e078035c99ad26bc4e8d72740
  decide +kernel

theorem part_lrrrrllrrlrllrlrlrlrl : start.l.r.r.r.r.l.l.r.r.l.r.l.l.r.l.r.l.r.l.r.l.ok :=
  Work.join start.l.r.r.r.r.l.l.r.r.l.r.l.l.r.l.r.l.r.l.r.l (by decide +kernel) part_lrrrrllrrlrllrlrlrlrll part_lrrrrllrrlrllrlrlrlrlr

theorem part_lrrrrllrrlrllrlrlrlrrl : start.l.r.r.r.r.l.l.r.r.l.r.l.l.r.l.r.l.r.l.r.r.l.ok := by
  apply Work.checked _ 0x7ce34d98766c6cd86cd81e666a3b4d6c366c076731b361b33670e71b380eccd66366b303b3635a366c6ce607666ce1b358074ecd8d9b0d9b03a766c6ce1b3603b3636639c6e1ce07599b31ad35a35a6b40769b1b3639c0ecd8d98d9b1b36007563a3a9d0ecd9a366cd8366c6c1d9b1b360766b1b35873360ecd8d9b00f4771b87386cd83b35b4366c07a3b3639c366c1d9b346cd800eccc76661d9b18ecd8c1da698eccd0ecd8c766c6072e4ecc6798c3a7476663b3300
  decide +kernel

theorem part_lrrrrllrrlrllrlrlrlrrr : start.l.r.r.r.r.l.l.r.r.l.r.l.l.r.l.r.l.r.l.r.r.r.ok := by
  apply Work.checked _ 0x7e38d8e66c1d9d1b3a1b36079c6c6cd0ecd68d9ad0d9b01d9b1b361ce3706cd8d9b0e71b3603b34d9a0ece3670e71ce0d9b1b361ce366c07a66b4c6cd6980753ccd8d983a9d9ad1ad86cd80ee36368e67386e0759ac1e67386cd8738e6c39c0eb4cd8e99d30076663a3b331d0eb4d9b0d9b360da6c6c1da6ce0759b361b366c1b36360ecd8d9b00f4766e1b86cd83ce341e8ee370e70d9b0766c73003b327669872ecd887593b330e5da41cb93a5d88e7472ec80
  decide +kernel

theorem part_lrrrrllrrlrllrlrlrlrr : start.l.r.r.r.r.l.l.r.r.l.r.l.l.r.l.r.l.r.l.r.r.ok :=
  Work.join start.l.r.r.r.r.l.l.r.r.l.r.l.l.r.l.r.l.r.l.r.r (by decide +kernel) part_lrrrrllrrlrllrlrlrlrrl part_lrrrrllrrlrllrlrlrlrrr

theorem part_lrrrrllrrlrllrlrlrlr : start.l.r.r.r.r.l.l.r.r.l.r.l.l.r.l.r.l.r.l.r.ok :=
  Work.join start.l.r.r.r.r.l.l.r.r.l.r.l.l.r.l.r.l.r.l.r (by decide +kernel) part_lrrrrllrrlrllrlrlrlrl part_lrrrrllrrlrllrlrlrlrr

theorem part_lrrrrllrrlrllrlrlrl : start.l.r.r.r.r.l.l.r.r.l.r.l.l.r.l.r.l.r.l.ok :=
  Work.join start.l.r.r.r.r.l.l.r.r.l.r.l.l.r.l.r.l.r.l (by decide +kernel) part_lrrrrllrrlrllrlrlrll part_lrrrrllrrlrllrlrlrlr

theorem part_lrrrrllrrlrllrlrlrrl : start.l.r.r.r.r.l.l.r.r.l.r.l.l.r.l.r.l.r.r.l.ok := by
  apply Work.checked _ 0x1d9bc1d1b4d1f0f18f9721da3703a6e60365c9d3ad2358dd1c0ef50dd6c0da6e90e678d0f666e30768d6e607b339983b46b5b3601bc6375a37401e96d898fa48ece70ce71ce1b0ec5ad8875b16ce70e1aec4035749b1b86aae6c71a678a8d9a6a6a9b3639b0d98d4d9b86c69ca0d6a5d355aa06d8c6b36366c3a5ed15474e8e4d6cc761b3837528d78e460db2e40
  decide +kernel

theorem part_lrrrrllrrlrllrlrlrrrl : start.l.r.r.r.r.l.l.r.r.l.r.l.l.r.l.r.l.r.r.r.l.ok := by
  apply Work.checked _ 0x6b4d68e70f52969cb4d69ad0eb434da66c9b368d9b06ad99c8738357528db49c674b5b1c3a8d1e503d2d0da6e46cda1b361b697238cd69ad38d9871c8f28ea56e58a4d69ad1b3a1b4da369b41ad3666c1b63ac1ad35a369ad0da6d1b4da0d66cd836731ad681aba5c8e33969ad335a61d68686b4e369b46c36cd0e70d9b46c6d368d86b6686b63ac0f2d15ab5a66d238c072e4de471b8c0
  decide +kernel

theorem part_lrrrrllrrlrllrlrlrrrrl : start.l.r.r.r.r.l.l.r.r.l.r.l.l.r.l.r.l.r.r.r.r.l.ok := by
  apply Work.checked _ 0x1aeb986cd69b36075b0d99b366c06e3366c36c35b1d0e71b1b361b61ad3670dac078d9ad9a0f1acd9b3603a71c9ad38d5b1d01d99ce343b3358d9b1b3603b33661d9b1ad8d9b00d9b19b3635b1ad06b669b3606cd8cd9a6cd835b363667300ec766c6cd8d981d8ecd8d69b40759b360d6b366c0ecd9b06b5a6cd800db362d9b18e5c876c5b3631e41d9b18ecd8c3b62766c60ece70e39c73870db16cd880
  decide +kernel

theorem part_lrrrrllrrlrllrlrlrrrrr : start.l.r.r.r.r.l.l.r.r.l.r.l.l.r.l.r.l.r.r.r.r.r.ok := by
  apply Work.checked _ 0x1aeb661aeb41d6cc366b6681b64ea34e5b38758721e370f1ceb40d6e390766c6c738e703b3635a746b4c0ecd8e71b0799b1acd6366b00d9c66ccd39c6c6cd81adad06cd8cd9b1b36366c0d6b4d9b00eb4759ccd075a3b363666cc0756ccd83743b34d9a6c1adad003a76c471bc8e1d6c4ecd8c35e43c9d9b11ae80
  decide +kernel

theorem part_lrrrrllrrlrllrlrlrrrr : start.l.r.r.r.r.l.l.r.r.l.r.l.l.r.l.r.l.r.r.r.r.ok :=
  Work.join start.l.r.r.r.r.l.l.r.r.l.r.l.l.r.l.r.l.r.r.r.r (by decide +kernel) part_lrrrrllrrlrllrlrlrrrrl part_lrrrrllrrlrllrlrlrrrrr

theorem part_lrrrrllrrlrllrlrlrrr : start.l.r.r.r.r.l.l.r.r.l.r.l.l.r.l.r.l.r.r.r.ok :=
  Work.join start.l.r.r.r.r.l.l.r.r.l.r.l.l.r.l.r.l.r.r.r (by decide +kernel) part_lrrrrllrrlrllrlrlrrrl part_lrrrrllrrlrllrlrlrrrr

theorem part_lrrrrllrrlrllrlrlrr : start.l.r.r.r.r.l.l.r.r.l.r.l.l.r.l.r.l.r.r.ok :=
  Work.join start.l.r.r.r.r.l.l.r.r.l.r.l.l.r.l.r.l.r.r (by decide +kernel) part_lrrrrllrrlrllrlrlrrl part_lrrrrllrrlrllrlrlrrr

theorem part_lrrrrllrrlrllrlrlr : start.l.r.r.r.r.l.l.r.r.l.r.l.l.r.l.r.l.r.ok :=
  Work.join start.l.r.r.r.r.l.l.r.r.l.r.l.l.r.l.r.l.r (by decide +kernel) part_lrrrrllrrlrllrlrlrl part_lrrrrllrrlrllrlrlrr

theorem part_lrrrrllrrlrllrlrl : start.l.r.r.r.r.l.l.r.r.l.r.l.l.r.l.r.l.ok :=
  Work.join start.l.r.r.r.r.l.l.r.r.l.r.l.l.r.l.r.l (by decide +kernel) part_lrrrrllrrlrllrlrll part_lrrrrllrrlrllrlrlr

theorem part_lrrrrllrrlrllrlrrll : start.l.r.r.r.r.l.l.r.r.l.r.l.l.r.l.r.r.l.l.ok := by
  apply Work.checked _ 0x1f3b360e4e75a135a6ae526d395ae638473a1b363699b8e18d6c9ce8e366c6c30da79803ecd875a1b4dd1c7363704f38d8e71ce0e073d23b34d41d9b0eb4355b36370e71ce0da1e71ce1ce39c1ad80ed51e00
  decide +kernel

theorem part_lrrrrllrrlrllrlrrlrll : start.l.r.r.r.r.l.l.r.r.l.r.l.l.r.l.r.r.l.r.l.l.ok := by
  apply Work.checked _ 0x1d95e71ce1cce61b36703ce3358d9b1e0366b1ad86e396361b36365a6ad0d9b1ad368371b1b8d86cd8d66c0ec1ce363671b8366c6b4d686cd8da6d06cd8d9b0d9b1b3606d80ecad6c1e67381b34d9b0d9c6d368738d6c1b36366c39b1cd81c35ac738da7439c73839c6cd86d8db03a03b362da6c6b9c35cc07b47a1dc8f301b8d6363673873839c738738e706e370e786e06cd8e9c738366c7638e701b3359b0371b8738dc1ccd8e71b0d9b1b8dc0dcc6d86e636c0d9a6b4d807ccec6c0f4e3cc740d9b1b361b8dc3786e0db1b60e73a1ce706e8dd0366cc1b2d4e6e1cd86e3707336371b06cd9b000
  decide +kernel

theorem part_lrrrrllrrlrllrlrrlrlr : start.l.r.r.r.r.l.l.r.r.l.r.l.l.r.l.r.r.l.r.l.r.ok := by
  apply Work.checked _ 0x1f47a16c9b3364e6c7361d8ec1cd8e6c366c1d0ed8db0e70db1b61ce0db039c5b275a3ad82dc472d3968d5ca35b4750d59ab46b2cd9b1686cd8d5b2c09b35a35b0dc78b91b35a0d69b51d2ce5a1b4da395ad06b358d9969b32d0d9b1b2d365a0703b8ce71c31e71b1ce2706cd63a5a6b63a36613669b361b36363718d9b1b368738d6c08356a6e370e70d66c366cc1d9c7386cd86ccd6c6c0766c3b360ce713b31d986738c366e1acd5c1b36359ac1b8e70dc6e0d9b86cdc06d0dc758b91b8e586e3968dc6c1b8dc35c6b8366e1acd60e71ce1ce39c1b8dc371b80d9b01e716c9b43ce2b66c0d9b1b3635b0db1d0d9b1b361b3635b031b36366c366c6b358738d9b06cdc366e0e6c73607400
  decide +kernel

theorem part_lrrrrllrrlrllrlrrlrl : start.l.r.r.r.r.l.l.r.r.l.r.l.l.r.l.r.r.l.r.l.ok :=
  Work.join start.l.r.r.r.r.l.l.r.r.l.r.l.l.r.l.r.r.l.r.l (by decide +kernel) part_lrrrrllrrlrllrlrrlrll part_lrrrrllrrlrllrlrrlrlr

theorem part_lrrrrllrrlrllrlrrlrr : start.l.r.r.r.r.l.l.r.r.l.r.l.l.r.l.r.r.l.r.r.ok := by
  apply Work.checked _ 0x1fb33660f59ac0f1e0f9c69ce307cb3507b083f5a15e8a0
  decide +kernel

theorem part_lrrrrllrrlrllrlrrlr : start.l.r.r.r.r.l.l.r.r.l.r.l.l.r.l.r.r.l.r.ok :=
  Work.join start.l.r.r.r.r.l.l.r.r.l.r.l.l.r.l.r.r.l.r (by decide +kernel) part_lrrrrllrrlrllrlrrlrl part_lrrrrllrrlrllrlrrlrr

theorem part_lrrrrllrrlrllrlrrl : start.l.r.r.r.r.l.l.r.r.l.r.l.l.r.l.r.r.l.ok :=
  Work.join start.l.r.r.r.r.l.l.r.r.l.r.l.l.r.l.r.r.l (by decide +kernel) part_lrrrrllrrlrllrlrrll part_lrrrrllrrlrllrlrrlr

theorem part_lrrrrllrrlrllrlrrr : start.l.r.r.r.r.l.l.r.r.l.r.l.l.r.l.r.r.r.ok := by
  apply Work.checked _ 0x7d9a638e70f5a1ed07380f9d9b0727b43ad0e40f3e0f96c741f483db307b2d9b01cf80f527ac471b8d7a29875371c6b4738d9b0e9d04e6cd8d8e71ce1d38235b2c79689b6636e8cd910ed9275b311d393a794807e87b641b87b330f66c609d6cc4ead5a0f27ac43a7b06f20f38d8ec761ce0e1e65a78e2d906cd69b0d9726d368d58d9d1b04d6cd1b36358e9c74e8738d821d6c93acd836a6ae71c6c89cd69ccd8d9b0400f9c72738d07d4e738d8da237a50e75a91ceb4839ad4731cecc8e75007b33ad8713675c4f41e93ad8f2439e9800
  decide +kernel

theorem part_lrrrrllrrlrllrlrr : start.l.r.r.r.r.l.l.r.r.l.r.l.l.r.l.r.r.ok :=
  Work.join start.l.r.r.r.r.l.l.r.r.l.r.l.l.r.l.r.r (by decide +kernel) part_lrrrrllrrlrllrlrrl part_lrrrrllrrlrllrlrrr

theorem part_lrrrrllrrlrllrlr : start.l.r.r.r.r.l.l.r.r.l.r.l.l.r.l.r.ok :=
  Work.join start.l.r.r.r.r.l.l.r.r.l.r.l.l.r.l.r (by decide +kernel) part_lrrrrllrrlrllrlrl part_lrrrrllrrlrllrlrr

theorem part_lrrrrllrrlrllrl : start.l.r.r.r.r.l.l.r.r.l.r.l.l.r.l.ok :=
  Work.join start.l.r.r.r.r.l.l.r.r.l.r.l.l.r.l (by decide +kernel) part_lrrrrllrrlrllrll part_lrrrrllrrlrllrlr

theorem part_lrrrrllrrlrllrrllll : start.l.r.r.r.r.l.l.r.r.l.r.l.l.r.r.l.l.l.l.ok := by
  apply Work.checked _ 0x6cf33c781e7079d87c0f4e073c3b0f1c3d1c78e0799b0e6730eb1b0ecd86b4748d9b1b1b34d61b3636366c6c1ad86cd3668d9b1b1b36360db06ad99a35b334399cd835b3346b66686cd80e71d386b46acd635a6b466b4d8c1ad3359ac6b4d63359b181b34d3b1d86ccd8d5b03578f0d99c6b800
  decide +kernel

theorem part_lrrrrllrrlrllrrlllr : start.l.r.r.r.r.l.l.r.r.l.r.l.l.r.r.l.l.l.r.ok := by
  apply Work.checked _ 0x1b357638db47607b1c763c07a6766c3b03cced87601cd3d87839a7c3c0d7b0f06f83e01b34cdb398738e70359d9b06b9c7380d79c6e079c6c1acecd8366c0d9b1b1b36361b3636366c6c1cce706cd8d8d9b1b30d9b1b1b36360d6c1acd6366c6c6cd8d836c6c6d8d6c0d66b1b3636366c6c1b38dc6d00d738e70d9b06ccd8d6c35a6b46c6d36381ae71ce83b360d99c6b86b4d68e35a6c6079c6c34eb61d86ccd9b0e66b603b361a763b0d99b61b336800
  decide +kernel

theorem part_lrrrrllrrlrllrrlll : start.l.r.r.r.r.l.l.r.r.l.r.l.l.r.r.l.l.l.ok :=
  Work.join start.l.r.r.r.r.l.l.r.r.l.r.l.l.r.r.l.l.l (by decide +kernel) part_lrrrrllrrlrllrrllll part_lrrrrllrrlrllrrlllr

theorem part_lrrrrllrrlrllrrllrl : start.l.r.r.r.r.l.l.r.r.l.r.l.l.r.r.l.l.r.l.ok := by
  apply Work.checked _ 0x1ec7618f63b0c3ad36696cd21d9b2d41e71b33583b36681cd68ec9d0e674e0e6c738763c06ed836d83b86c36766c1cce61d68d8366c71ad8d86d8cdb1869ad38da70e5b4c31b3636366c6d0d9b1b1b36360d8d69b1acdb06cd8d8d9b1b06c0dad8786cd8b66c4da96d8878d8db16b626cb641b66c35a359b16cd89ad35a2d69ad10d699b362d9b135a6b45b35a200
  decide +kernel

theorem part_lrrrrllrrlrllrrllrr : start.l.r.r.r.r.l.l.r.r.l.r.l.l.r.r.l.l.r.r.ok := by
  apply Work.checked _ 0x1d8ec339c73863b1d86738e70c399cc6c6b3535a6b16b3621b2d5a9acd8b66c41ad33c71b338d60d738d999ac0739c73835a6cc9ad439ce39c1b664da83c6cd86b63c1e366c3b1e01ce39c35a366b4d687339c0d699d66b0d9ce039c7386b1b35a6c39c7381acceb361ce39c035a6c6c6cd8d86cd8cd9b1c1b1b3636366c6c35b19b3638361b3636366c6b8366c6c6d36360d6c366c6c6cd8db06cd8d8d9b1b06d0366c6c7339c366c1ad35a2d9b135a6b45b35a21b336731b60d9ad16cd89ad68b66b106ccb9c7386cd835a6c66cd8c6b4d68cd69ad1835738e70d9b06b4d8cd9b135a6b45ad35a200
  decide +kernel

theorem part_lrrrrllrrlrllrrllr : start.l.r.r.r.r.l.l.r.r.l.r.l.l.r.r.l.l.r.ok :=
  Work.join start.l.r.r.r.r.l.l.r.r.l.r.l.l.r.r.l.l.r (by decide +kernel) part_lrrrrllrrlrllrrllrl part_lrrrrllrrlrllrrllrr

theorem part_lrrrrllrrlrllrrll : start.l.r.r.r.r.l.l.r.r.l.r.l.l.r.r.l.l.ok :=
  Work.join start.l.r.r.r.r.l.l.r.r.l.r.l.l.r.r.l.l (by decide +kernel) part_lrrrrllrrlrllrrlll part_lrrrrllrrlrllrrllr

theorem part_lrrrrllrrlrllrrlr : start.l.r.r.r.r.l.l.r.r.l.r.l.l.r.r.l.r.ok := by
  apply Work.checked _ 0x1
  decide +kernel

theorem part_lrrrrllrrlrllrrl : start.l.r.r.r.r.l.l.r.r.l.r.l.l.r.r.l.ok :=
  Work.join start.l.r.r.r.r.l.l.r.r.l.r.l.l.r.r.l (by decide +kernel) part_lrrrrllrrlrllrrll part_lrrrrllrrlrllrrlr

theorem part_lrrrrllrrlrllrrrlll : start.l.r.r.r.r.l.l.r.r.l.r.l.l.r.r.r.l.l.l.ok := by
  apply Work.checked _ 0x74e8ecd6b0d9b439c6cd86ce079c6b3583b3683b39c1e701dad83b3439c3b361d6873836699b36361b4b59b186c6b58d6d231ad33669a366c66cd8c36366c6cb66986c0eb66c1ce3a70758d68766c3a6730e9a1b3636366c6cd8366c66cd8d836359acd86b63366c706c36669b3346cd8cd9b1b06d86cd8d9a66cd8c3600
  decide +kernel

theorem part_lrrrrllrrlrllrrrllr : start.l.r.r.r.r.l.l.r.r.l.r.l.l.r.r.r.l.l.r.ok := by
  apply Work.checked _ 0x1d4eca3ab46b1729b8db0d9c6666cccd360d9b1ab335660ec7686b8dad0738d9b806b4d3b1e1b336365b035ce36666b80d5d8ec36b61db01f1d1d8ec01e69b30e9c74c36d8b64d96c86d96c9b340eb1d966b06b4eb3603b331ad1e67383cce701d66cd83ab66c0399cc6c6ce70d9b06cd3670cd9a6cd86c1b361b3634d9b1ac359b19ad36360d873398d8e71ce1b30e71ce19ce39c360dc6c366c66cd8d86cd8ce6731a1b3603c7474e1acd1b35b26c3b1e1e3b01ad34ecb4d8738ec7806cd8d3738e7078f0e780e5a766c1acec7474e806cd8db0d9b1b360d69b1b1ad36360d9b0d9b1b46cd8d9b06cd8d8d9b1b06b60d9b1cc6cd8e61ce39c36366c6c1b4e36706cd8d366c6cc366c6c6cd8d8366c00
  decide +kernel

theorem part_lrrrrllrrlrllrrrll : start.l.r.r.r.r.l.l.r.r.l.r.l.l.r.r.r.l.l.ok :=
  Work.join start.l.r.r.r.r.l.l.r.r.l.r.l.l.r.r.r.l.l (by decide +kernel) part_lrrrrllrrlrllrrrlll part_lrrrrllrrlrllrrrllr

theorem part_lrrrrllrrlrllrrrlrl : start.l.r.r.r.r.l.l.r.r.l.r.l.l.r.r.r.l.r.l.ok := by
  apply Work.checked _ 0x1ed36a1d8738dc0f6b31b6660eb660ec760355ae4d5acc8d9d0d69b2d91b35a06b569b62db10ecd96c83ad366c5b348766b501b39c3639e86bd073835b6265d29ad2d9b1c35b52335b49d10d99e36c1b3c1b3b360db360eb46b41b6336c70e5c8ba5b631c4d9b1b1b36361ab5a335a6b4706c6b4cd69b0e5ad8c300
  decide +kernel

theorem part_lrrrrllrrlrllrrrlrrll : start.l.r.r.r.r.l.l.r.r.l.r.l.l.r.r.r.l.r.r.l.l.ok := by
  apply Work.checked _ 0x1d9b0e673836ad686dad03b46b47a8f503ccd9b0738e9c1b365b26cb6435ad365c81d68d68eb4d968759ac035a6b471ad35a361cb6b4466d68b5a6b470dc89ad35a3635a6b46d835a6b466b4d68d836359b1c6b4d63686d4b5a6b47060d9ce1ad87356b4367381b398d8ed46cd81ce39c366c366b4d68738e70399cc6c6d69ad0e71ce01ad35a38d69ad1b0db19ad8c34d9ad1c6cd68e1cb6c618d69b1b1ad36361b35a38d69ad1b06c6cd8d8d9b1b0da6b471ad35a360d80
  decide +kernel
