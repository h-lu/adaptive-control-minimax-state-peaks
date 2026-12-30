module

public import PeakReview.Proofs.MixM2.Part0037

/-! Mixed root 2, leaves 669087 through 686814 of the proposed subdivision.
The unsigned trace checks both children even if an earlier guard could have closed their parent. -/

@[expose] public section

namespace StatePeaks.Proof.Mesh.Fast.M2

set_option maxHeartbeats 40000000
set_option maxRecDepth 32768

theorem part_llrlrlrlrlrrllrrlrlr : start.l.l.r.l.r.l.r.l.r.l.r.r.l.l.r.r.l.r.l.r.ok := by
  apply Work.checked _ 0x79d0ec3b1b8d9b1b3606d9cda03cf077073a71b398e67380f1b8d6c6cd8036b6367306ce6367383669ac6d3635a07a6d836c6b61b34d9a06d35b0e66b4738d6839c6b4738d9b06b52371b34d9ac1ccce71a3641b3678e1ccf1e0399e38738dc781ccd8d64e69cc6cd20dad8d7306ce636738359ac6cd3640d9b1b986ce3668e66c6d81b38db0e66c6d83669ad875074d6c399ad1ce35a0e71ad1ce366c1ad480
  decide +kernel

theorem part_llrlrlrlrlrrllrrlrl : start.l.l.r.l.r.l.r.l.r.l.r.r.l.l.r.r.l.r.l.ok :=
  Work.join start.l.l.r.l.r.l.r.l.r.l.r.r.l.l.r.r.l.r.l (by decide +kernel) part_llrlrlrlrlrrllrrlrll part_llrlrlrlrlrrllrrlrlr

theorem part_llrlrlrlrlrrllrrlrrll : start.l.l.r.l.r.l.r.l.r.l.r.r.l.l.r.r.l.r.r.l.l.ok := by
  apply Work.checked _ 0x1ccd98d9b1399cc6c8d696b513a745399cc6cc9b34e6366c46b549ad28d9ac9ad4672d26a6b34d69ab0ba4c399cc6c9cce631ad3a274ac6cce68e66c4e66cd1cc8d699ad44da751a46b396935366b26cd1c6cb926a0
  decide +kernel

theorem part_llrlrlrlrlrrllrrlrrlrl : start.l.l.r.l.r.l.r.l.r.l.r.r.l.l.r.r.l.r.r.l.r.l.ok := by
  apply Work.checked _ 0x78b9e1b39878dc0dd473cc876e3709b2e66c41e3750ed9b136e37081ae719b303b1e3c1cf381b8f0e71ce0f1b8738e701cf8e23666ec7610d9c6e2d9cc4d96cd8839e646cf8e21ad9733626e2d9cc40eb61d8738d8e71c03d61ece61b71b01e3d9b3601da9b661b36a1cda8e6c074e761bb0731d96c8c738e70d9b0d9d461b398d9b0d714d9b1ad1b2d9286e38d8ecb668639c6e1cc765b230e99cc6c6ac6cd8d9c35c506b4cd9a6a06ecd0de43b66c36cd80f51bb36076e361b66c0396d98db30db2790db31b661b536c80ec746b64e8733a6370d9639cc6c6cb0d9b1b474a6b4a3a7478e86cd8733a31cce63636586cd8d68d5b2535b1c74a0d5a96b480
  decide +kernel

theorem part_llrlrlrlrlrrllrrlrrlrr : start.l.l.r.l.r.l.r.l.r.l.r.r.l.l.r.r.l.r.r.l.r.r.ok := by
  apply Work.checked _ 0x1d8f1e0e770371b87339c1cdc399ce039e711b33d8f086ce716ce70e673826cb66c6cd841cf3239f1c435b2e71ce1b8e704e716ce70e6738206b5b18db30399ce1ccf1c1e38dc6c3c78738dc06ccdb636c239b69b610d9b1b2d9a6cd84d96cb6483667b1d846ccdb636c21b36365b36366c26cb669b361035b16cd8d86b4b66c6c037646ece076cd86d9b01ea376683b9c6c36cd8072db31b661b53721b536c8d9b01d8e8d6c6cd86d8738b1b363636586ccd9a3a3a94d6946cd8d9b0d8e666366c6c738b0d9b1b361ac6cb64a6b633a940d6c9d1ad4b5a41e3c36d9b0e0de61e1b6cd86d9c036c6e1e4e398db31c7930366ce1b366c1ce363653671b28e568d9b46c6ca6e363651ab52b506b34d69ab0ea80
  decide +kernel

theorem part_llrlrlrlrlrrllrrlrrlr : start.l.l.r.l.r.l.r.l.r.l.r.r.l.l.r.r.l.r.r.l.r.ok :=
  Work.join start.l.l.r.l.r.l.r.l.r.l.r.r.l.l.r.r.l.r.r.l.r (by decide +kernel) part_llrlrlrlrlrrllrrlrrlrl part_llrlrlrlrlrrllrrlrrlrr

theorem part_llrlrlrlrlrrllrrlrrl : start.l.l.r.l.r.l.r.l.r.l.r.r.l.l.r.r.l.r.r.l.ok :=
  Work.join start.l.l.r.l.r.l.r.l.r.l.r.r.l.l.r.r.l.r.r.l (by decide +kernel) part_llrlrlrlrlrrllrrlrrll part_llrlrlrlrlrrllrrlrrlr

theorem part_llrlrlrlrlrrllrrlrrr : start.l.l.r.l.r.l.r.l.r.l.r.r.l.l.r.r.l.r.r.r.ok := by
  apply Work.checked _ 0x1f1c7383cbcc78e1cf01cec71b398e673803ce1e5cf0f83c7873c00dce3c783c79c0738db1b83b1e36c0e69cd1b34d9a1cce68d906cd9ec38733c780e678e1ce371e0734da359a39a731b3481b8e39b1cd8733987398f30399cc79873398f381b3365b20d9b1b986ce3668e6c6c733606ce36c399b1b60d9a6b1d4079e18e6db073c1cce633673183738f1e0f1b9c0738db1b83c71b636c0e69cd1d327339a39903e3d0e781ce63ce0e7b03b2d906e38e6731d87398f30399cc6e61cce63ce06ce365b200
  decide +kernel

theorem part_llrlrlrlrlrrllrrlrr : start.l.l.r.l.r.l.r.l.r.l.r.r.l.l.r.r.l.r.r.ok :=
  Work.join start.l.l.r.l.r.l.r.l.r.l.r.r.l.l.r.r.l.r.r (by decide +kernel) part_llrlrlrlrlrrllrrlrrl part_llrlrlrlrlrrllrrlrrr

theorem part_llrlrlrlrlrrllrrlr : start.l.l.r.l.r.l.r.l.r.l.r.r.l.l.r.r.l.r.ok :=
  Work.join start.l.l.r.l.r.l.r.l.r.l.r.r.l.l.r.r.l.r (by decide +kernel) part_llrlrlrlrlrrllrrlrl part_llrlrlrlrlrrllrrlrr

theorem part_llrlrlrlrlrrllrrl : start.l.l.r.l.r.l.r.l.r.l.r.r.l.l.r.r.l.ok :=
  Work.join start.l.l.r.l.r.l.r.l.r.l.r.r.l.l.r.r.l (by decide +kernel) part_llrlrlrlrlrrllrrll part_llrlrlrlrlrrllrrlr

theorem part_llrlrlrlrlrrllrrrlll : start.l.l.r.l.r.l.r.l.r.l.r.r.l.l.r.r.r.l.l.l.ok := by
  apply Work.checked _ 0x6cd96cd0d936a5366ad91c9a8e9c56ca68dc6cd399b06b58c6ad929b365b2364d946cd638ba7193560da8
  decide +kernel

theorem part_llrlrlrlrlrrllrrrllrl : start.l.l.r.l.r.l.r.l.r.l.r.r.l.l.r.r.r.l.l.r.l.ok := by
  apply Work.checked _ 0x6cd8d9b0e36535a6cd85a3ab4756a1b19a9d4eb22c366c6cd86d1b389b36366c38d94756a3ab50d8e4d94ead1d5aa1b1a6a0
  decide +kernel

theorem part_llrlrlrlrlrrllrrrllrr : start.l.l.r.l.r.l.r.l.r.l.r.r.l.l.r.r.r.l.l.r.r.ok := by
  apply Work.checked _ 0x1e3673339c60dcd99b303e70f38760f3879c381f3879c3b079c3ce1d807c6c9b326e744e7143ce3ad1c370ece1c764e1ce30d981ec6770c3ccf460dac6d983ab1d5a86c1f1cf0c6d83d8f3870f1b8c0dce37136539c7272877389ce29ce37136503d8cf187c678cc1cd8db06e8c0ec6d8e71c738e81b673339c607ce1e71d3a079c3ce1d80f3ce3b1d80f3879c74e803b39c39c7383b1b383661e6738761b3603b39875cc1b59b0dcb4d81d5a8ead4360f9c3ce1d83b1e70e07ce1e71b0763ce1d807b471d68e1b31d9b0e39c39c46c3ce39c370e71ce1ce30d60799e30f33d1836b1b660eac756a1b00
  decide +kernel

theorem part_llrlrlrlrlrrllrrrllr : start.l.l.r.l.r.l.r.l.r.l.r.r.l.l.r.r.r.l.l.r.ok :=
  Work.join start.l.l.r.l.r.l.r.l.r.l.r.r.l.l.r.r.r.l.l.r (by decide +kernel) part_llrlrlrlrlrrllrrrllrl part_llrlrlrlrlrrllrrrllrr

theorem part_llrlrlrlrlrrllrrrll : start.l.l.r.l.r.l.r.l.r.l.r.r.l.l.r.r.r.l.l.ok :=
  Work.join start.l.l.r.l.r.l.r.l.r.l.r.r.l.l.r.r.r.l.l (by decide +kernel) part_llrlrlrlrlrrllrrrlll part_llrlrlrlrlrrllrrrllr

theorem part_llrlrlrlrlrrllrrrlrl : start.l.l.r.l.r.l.r.l.r.l.r.r.l.l.r.r.r.l.r.l.ok := by
  apply Work.checked _ 0x6d8db0e9c6c6d3c8d60d9b1b361ab643666cd85a39b46cd8e66c1ab668c6cb64a3666ce1b466b366389ab52b50e71b6368da68dc731b61b33653681b363596b486cd6366b43355cab246d8db0e71b1d38d8366c6cd86ad90d9a6cd85a1b3a37560d5a393666ce1b468d96c95ab528355a5b2b528
  decide +kernel

theorem part_llrlrlrlrlrrllrrrlrrl : start.l.l.r.l.r.l.r.l.r.l.r.r.l.l.r.r.r.l.r.r.l.ok := by
  apply Work.checked _ 0x6ce6367383566b0d69b61ab646366c6cd86d1b4e23a9d46cd686c9b4a7656ca3ad2363939436761ccec1b365b21b38d96c8d1b398d9d0d69b50d69b46ad91a1d9b1b360d3653a9d46cd686c9b4a0
  decide +kernel

theorem part_llrlrlrlrlrrllrrrlrrr : start.l.l.r.l.r.l.r.l.r.l.r.r.l.l.r.r.r.l.r.r.r.ok := by
  apply Work.checked _ 0x1b39ad0d9b1b361b35b0e66d80e6c6d68e71c738e80ef33b1d80e79c763b007f63c06f33b1d801e66d360d76c9b4074cd9b3364d96c86cdc71b26cb640eb49d46ad981f3879c74e81e70f387603cf38ec7603ce1e71d3a00eb9c39c7383b1b83661e6738761b3603b39875b06d69b0dcb9360756a3ab50d80db386cd8d9e60ec761e63cc06b6d0d69b361b8db0db1d807dccf1e00fe603676cc6d9073d9b0db300ecec761b1b29ce36364399ce363639c6c73881ad9a6cd603bccec76039e71d8ec01f763c06f33b1d801f271b4d8376c9b4074e8d6ccd9365c86cdc71b26cb640eb49e51ab6600
  decide +kernel

theorem part_llrlrlrlrlrrllrrrlrr : start.l.l.r.l.r.l.r.l.r.l.r.r.l.l.r.r.r.l.r.r.ok :=
  Work.join start.l.l.r.l.r.l.r.l.r.l.r.r.l.l.r.r.r.l.r.r (by decide +kernel) part_llrlrlrlrlrrllrrrlrrl part_llrlrlrlrlrrllrrrlrrr

theorem part_llrlrlrlrlrrllrrrlr : start.l.l.r.l.r.l.r.l.r.l.r.r.l.l.r.r.r.l.r.ok :=
  Work.join start.l.l.r.l.r.l.r.l.r.l.r.r.l.l.r.r.r.l.r (by decide +kernel) part_llrlrlrlrlrrllrrrlrl part_llrlrlrlrlrrllrrrlrr

theorem part_llrlrlrlrlrrllrrrl : start.l.l.r.l.r.l.r.l.r.l.r.r.l.l.r.r.r.l.ok :=
  Work.join start.l.l.r.l.r.l.r.l.r.l.r.r.l.l.r.r.r.l (by decide +kernel) part_llrlrlrlrlrrllrrrll part_llrlrlrlrlrrllrrrlr

theorem part_llrlrlrlrlrrllrrrrl : start.l.l.r.l.r.l.r.l.r.l.r.r.l.l.r.r.r.r.l.ok := by
  apply Work.checked _ 0x78b739c1ee03b19e366cd6839e700f3a1d36c356a1cdc706cd96cc3669b35870e6d46ad9887b1b60d6c6b61b34d66c0f3874db0d6a0dc6cd366b07335a39c6a3646cd96cc3669b31a03a761b398d9ce0738d9a3671b360d65acc1b3a6d8399a73346c1b39c36738359a6d350d69b361ab6468f26b9c1ab661b4c86d8d6c399ce1ce39c0dc6c6cd86ec8dc366cc1ad353669b20e746b98d9ce0738d68e71b360d5acc0d9e387337381ad35a366c6cd06cd8d9b0d96b343691ae70d9ce0d666cd0d69b361ab64606ad9a2b694d568d66a6cd36459ab668a6d4ab540
  decide +kernel

theorem part_llrlrlrlrlrrllrrrrrll : start.l.l.r.l.r.l.r.l.r.l.r.r.l.l.r.r.r.r.r.l.l.ok := by
  apply Work.checked _ 0x7336364e6731ac8e4da4d69b26cd36458d96cc55b52a399cc6cd273398d9b11ad526b4a7336364e66c6c8e4e51acd35a6ac2e93365b3150
  decide +kernel

theorem part_llrlrlrlrlrrllrrrrrlrl : start.l.l.r.l.r.l.r.l.r.l.r.r.l.l.r.r.r.r.r.l.r.l.ok := by
  apply Work.checked _ 0x1ccf1c39c78e0f1e1b8d86e3c39c6e03666db1b611b336d8db086cd8d96cd366c26cb65b241b33d8f08d99b6c6d84366c6e2d9b1b3984d96cd366c206cd8d9b18d9b1b363036731b39c1ce3670f1c6ce0736b688db690d99b2da9360e66db1b611cdad886ce365b2d9272ea40d9b1acc6cd8d9a680de31e1b6cd87981bb360f43b66c36cd806d8ec36c9c731b663c8da701cd9b0d6cd839b46c6ca6ce3651cad1b4d6c363714e6c6c6ca356c95ca0d669ad3587541ce367383c71b3c9c0d9b1b361ce3639c6c0d9cc6cd9c1b2d4d4d8d99b29b2d46b06ad920
  decide +kernel

theorem part_llrlrlrlrlrrllrrrrrlrr : start.l.l.r.l.r.l.r.l.r.l.r.r.l.l.r.r.r.r.r.l.r.r.ok := by
  apply Work.checked _ 0x1b39c3673839c6d8f078e366c0e6c6d6d11e36d21b38d96ad49b06ccdb636c239b5b44366c6cb65b31365b5206d3635a6366d1b34c0d6c6ce61cce70e71e381b8d8d9b0e6da46e1ccd9835a6c9b34d903c71e3c1e3c37670781ccd8d9b0d9cc6cd81b398d9b38365ca729b1b8e365365a8d60d5ac91ccf1c399e3c0e66cd1b36366c0d9b1b361acb56686d20
  decide +kernel

theorem part_llrlrlrlrlrrllrrrrrlr : start.l.l.r.l.r.l.r.l.r.l.r.r.l.l.r.r.r.r.r.l.r.ok :=
  Work.join start.l.l.r.l.r.l.r.l.r.l.r.r.l.l.r.r.r.r.r.l.r (by decide +kernel) part_llrlrlrlrlrrllrrrrrlrl part_llrlrlrlrlrrllrrrrrlrr

theorem part_llrlrlrlrlrrllrrrrrl : start.l.l.r.l.r.l.r.l.r.l.r.r.l.l.r.r.r.r.r.l.ok :=
  Work.join start.l.l.r.l.r.l.r.l.r.l.r.r.l.l.r.r.r.r.r.l (by decide +kernel) part_llrlrlrlrlrrllrrrrrll part_llrlrlrlrlrrllrrrrrlr

theorem part_llrlrlrlrlrrllrrrrrr : start.l.l.r.l.r.l.r.l.r.l.r.r.l.l.r.r.r.r.r.r.ok := by
  apply Work.checked _ 0x7a70ec3b1d3b0d9b1b3981e366d35b00f8f079c1d3b1c7339c39c7380ec73a366c6cd8039ae6367381b39c3678e0d9a6b1b4d8d681ec6d835b1b3986cd359b01ad8d9b0e66b4738d6839c6cd1b38d9b06ad9239d1b34d9ac1ccd68e71ad0da06b67b0e1ccf1ec0399e3c1ce371e07634da359a39a7346cd3580e6b98d9cc1b398d9e383669ac6d3635a0366c6e61b38d9a3b1b1b1ccd81ccd8db0e66c6d83599ac741b635b0e66b4738d6839c6cd1b38d9b06ad480
  decide +kernel

theorem part_llrlrlrlrlrrllrrrrr : start.l.l.r.l.r.l.r.l.r.l.r.r.l.l.r.r.r.r.r.ok :=
  Work.join start.l.l.r.l.r.l.r.l.r.l.r.r.l.l.r.r.r.r.r (by decide +kernel) part_llrlrlrlrlrrllrrrrrl part_llrlrlrlrlrrllrrrrrr

theorem part_llrlrlrlrlrrllrrrr : start.l.l.r.l.r.l.r.l.r.l.r.r.l.l.r.r.r.r.ok :=
  Work.join start.l.l.r.l.r.l.r.l.r.l.r.r.l.l.r.r.r.r (by decide +kernel) part_llrlrlrlrlrrllrrrrl part_llrlrlrlrlrrllrrrrr

theorem part_llrlrlrlrlrrllrrr : start.l.l.r.l.r.l.r.l.r.l.r.r.l.l.r.r.r.ok :=
  Work.join start.l.l.r.l.r.l.r.l.r.l.r.r.l.l.r.r.r (by decide +kernel) part_llrlrlrlrlrrllrrrl part_llrlrlrlrlrrllrrrr

theorem part_llrlrlrlrlrrllrr : start.l.l.r.l.r.l.r.l.r.l.r.r.l.l.r.r.ok :=
  Work.join start.l.l.r.l.r.l.r.l.r.l.r.r.l.l.r.r (by decide +kernel) part_llrlrlrlrlrrllrrl part_llrlrlrlrlrrllrrr

theorem part_llrlrlrlrlrrllr : start.l.l.r.l.r.l.r.l.r.l.r.r.l.l.r.ok :=
  Work.join start.l.l.r.l.r.l.r.l.r.l.r.r.l.l.r (by decide +kernel) part_llrlrlrlrlrrllrl part_llrlrlrlrlrrllrr

theorem part_llrlrlrlrlrrll : start.l.l.r.l.r.l.r.l.r.l.r.r.l.l.ok :=
  Work.join start.l.l.r.l.r.l.r.l.r.l.r.r.l.l (by decide +kernel) part_llrlrlrlrlrrlll part_llrlrlrlrlrrllr

theorem part_llrlrlrlrlrrlrll : start.l.l.r.l.r.l.r.l.r.l.r.r.l.r.l.l.ok := by
  apply Work.checked _ 0x74
  decide +kernel

theorem part_llrlrlrlrlrrlrlrl : start.l.l.r.l.r.l.r.l.r.l.r.r.l.r.l.r.l.ok := by
  apply Work.checked _ 0x7cae50b670f45b0f670ce4e56a3a5c9ca1d9c1c8fc968e8356a6ad0d564f29d476716ce26e370b66c41ce3b8d8b71c41b361d4cea8e6750da1e713ce23d8e27b1e10f3362d69367317483a9d479c4f388771b85b36273362d690366c3b25d267533b24c61ecb668669d68c9ab1d9c3393ad98668d5a8334fa8ad952ead919729a19a1ce3ce2e710ce8ed91da8766c5b8dc26cd8b5b10738f32d9b13996cd881d8399d46676a33a399d690c3d9b1b13a3b25d23ca747648d5a87647b334d9b1b099b5a4c6b4766c6c4e8eb4cd9b1898e9686306ad4b56a61aab5c948f2b52e5465d55ab5228
  decide +kernel

theorem part_llrlrlrlrlrrlrlrrl : start.l.l.r.l.r.l.r.l.r.l.r.r.l.r.l.r.r.l.ok := by
  apply Work.checked _ 0x6b4bd49698ad696b494
  decide +kernel

theorem part_llrlrlrlrlrrlrlrrrl : start.l.l.r.l.r.l.r.l.r.l.r.r.l.r.l.r.r.r.l.ok := by
  apply Work.checked _ 0x76d86d84ed3b08eb66c36cd82765c90ed362b5b450f63c27b1e11dce1b613b4db0876731749b4d8a0d699ad30d6974b493b36366cc27a91b666cc4c6b4d5a95a8766cd87366c13b2e48eccd9ad09ea43a6b68ad5a941aad691b548d72aad9572a465b8e8a3ce27991ec713d8f08766c5ad26ce62e90753a8f389e710ee370b66c4e66c5ad206cd3366c61d92e93399d926276d86d84ed3688ecd9b0db3609d972435b4da2b5b450f63c27b1e11dce1b613b368876731749b4da2835a69ad30d6974b4c47d15b2a5d5b232e530cd3a5caab655ca9190daa8e4
  decide +kernel

theorem part_llrlrlrlrlrrlrlrrrr : start.l.l.r.l.r.l.r.l.r.l.r.r.l.r.l.r.r.r.r.ok := by
  apply Work.checked _ 0x738ece2e71371b16b620e71d9c5b388366c66cc399c733a1b0f327991e713e388766c5ad26ce62e90753a8f327990ee370b5b1366c5ad206cd3366c61d92e93399d92623d96d0cd3ad14d53b38669d6c3346ad419a7d15aa9756c8ae523343a9d476717388ecd8db0b669b441ce3b38b67106cce3666cc1cce98e67436707b38669cb49b3943c393d96cd0cd3ad19354ece19a75b30cd1ab506683695a96ad48d55aa4
  decide +kernel

theorem part_llrlrlrlrlrrlrlrrr : start.l.l.r.l.r.l.r.l.r.l.r.r.l.r.l.r.r.r.ok :=
  Work.join start.l.l.r.l.r.l.r.l.r.l.r.r.l.r.l.r.r.r (by decide +kernel) part_llrlrlrlrlrrlrlrrrl part_llrlrlrlrlrrlrlrrrr

theorem part_llrlrlrlrlrrlrlrr : start.l.l.r.l.r.l.r.l.r.l.r.r.l.r.l.r.r.ok :=
  Work.join start.l.l.r.l.r.l.r.l.r.l.r.r.l.r.l.r.r (by decide +kernel) part_llrlrlrlrlrrlrlrrl part_llrlrlrlrlrrlrlrrr

theorem part_llrlrlrlrlrrlrlr : start.l.l.r.l.r.l.r.l.r.l.r.r.l.r.l.r.ok :=
  Work.join start.l.l.r.l.r.l.r.l.r.l.r.r.l.r.l.r (by decide +kernel) part_llrlrlrlrlrrlrlrl part_llrlrlrlrlrrlrlrr

theorem part_llrlrlrlrlrrlrl : start.l.l.r.l.r.l.r.l.r.l.r.r.l.r.l.ok :=
  Work.join start.l.l.r.l.r.l.r.l.r.l.r.r.l.r.l (by decide +kernel) part_llrlrlrlrlrrlrll part_llrlrlrlrlrrlrlr

theorem part_llrlrlrlrlrrlrrl : start.l.l.r.l.r.l.r.l.r.l.r.r.l.r.r.l.ok := by
  apply Work.checked _ 0x738f0d68d9b13a6a7639c46cd5874da39b06d1b362366c59b362c39b1e38f0d6c3474cceb19838d55ab524f1b26d91b2cd947639c4f1b23566cb071ab549b34d58db26c6cad42d91acd8b365ac51d34ec68e66ac39cd1ce60da354f1b26d91b2cd94734f1a359b2c1c6b4a3ab645a6b362d066d5235a66c56ad4cd5628e6c7361cce99873639c1ad691ab5335689e363c70cd39a734733661e39b0d9cc1a6a8eb466756c8b439b1cd8e633474cceb4660da35696ad4c475a5a8b4d6b5450
  decide +kernel

theorem part_llrlrlrlrlrrlrrrlll : start.l.l.r.l.r.l.r.l.r.l.r.r.l.r.r.r.l.l.l.ok := by
  apply Work.checked _ 0x7e17d8763b3078f00f1f85cd3983d8dcb39c60f1e5839b1ad26d8d403f887f0b9b1cc03e661e669878bccd8e60f38d8e71c21d66b49acb41eb60f99879c7260ed64d66b480fc98f31d3983c798366cc6b51b35a0ead1ab1d749a8e868e9da6c31b63ab6461ae636366c6b07c98e9da6c30e9cc6b63606ccd9a356a3666cc6ad41ce370d34d8d5939999ac6ca8c3a69cb58d1ab51d35a35a87469ae3a34d94d635ac69ace8d1ad0a3e173639c1dad26ba43b0ed5ad21d831ecc63cc74e60f1e60d9b31ad473636683ad1ab1d749a3b06874d398d5a35a4e9a6b5a346b474e9a35a1d1a075a56a5ad2b5a520
  decide +kernel

theorem part_llrlrlrlrlrrlrrrllr : start.l.l.r.l.r.l.r.l.r.l.r.r.l.r.r.r.l.l.r.ok := by
  apply Work.checked _ 0x6bd61db21f0f03f51c7863e1738f076b49ae90ec3b56b48760c3ac6b49cd363568d690fa8e3c31b58d65ad207595ad296b2a0
  decide +kernel

theorem part_llrlrlrlrlrrlrrrll : start.l.l.r.l.r.l.r.l.r.l.r.r.l.r.r.r.l.l.ok :=
  Work.join start.l.l.r.l.r.l.r.l.r.l.r.r.l.r.r.r.l.l (by decide +kernel) part_llrlrlrlrlrrlrrrlll part_llrlrlrlrlrrlrrrllr

theorem part_llrlrlrlrlrrlrrrlrlll : start.l.l.r.l.r.l.r.l.r.l.r.r.l.r.r.r.l.r.l.l.l.ok := by
  apply Work.checked _ 0x1cd8ce6336399cc673398c6b3274ac3b271cd64d439999b1ce63398cd8753b23b2740
  decide +kernel

theorem part_llrlrlrlrlrrlrrrlrllr : start.l.l.r.l.r.l.r.l.r.l.r.r.l.r.r.r.l.r.l.l.r.ok := by
  apply Work.checked _ 0x1f13c7ca6dce1e1078f9906cd83c5d8e730e6c1b8dd90ed9ce1b39c1365ce39c371ce083c6e1db3626d9ce1b39c10366c0f85e7387381de6c6c31cb4ecb66861cad8e761ce1b1ab07c98de6c6c30dd8c78ad80ecd8da366c6c07a8f5b0dce3603c7b35b00ecda8e6c39b1ce03b6370d8ecb646366c731cce8c399cc738e61b1aca73398d6365b250d9c69d96cd0c6e370d8ead918739c39c36356399d3a1b1aca075a5b34d403ce31f0bb0f1dce2d9b1078f9c41e5a07e23f263d31bad183c7a60e6c6c7380fd05e7387381de6c6c31b8e363b34d9a187338d8e6399cc6c6ac1f3863766c6d830dd68c7338d8e606cd8d68d9b1b400
  decide +kernel

theorem part_llrlrlrlrlrrlrrrlrll : start.l.l.r.l.r.l.r.l.r.l.r.r.l.r.r.r.l.r.l.l.ok :=
  Work.join start.l.l.r.l.r.l.r.l.r.l.r.r.l.r.r.r.l.r.l.l (by decide +kernel) part_llrlrlrlrlrrlrrrlrlll part_llrlrlrlrlrrlrrrlrllr

theorem part_llrlrlrlrlrrlrrrlrlr : start.l.l.r.l.r.l.r.l.r.l.r.r.l.r.r.r.l.r.l.r.ok := by
  apply Work.checked _ 0x7f842f3c31e6730e787c1ce36339b181ce667960f3c39c1ce63b839e0ecb901ecce60e9ce33b1e5a00
  decide +kernel

theorem part_llrlrlrlrlrrlrrrlrl : start.l.l.r.l.r.l.r.l.r.l.r.r.l.r.r.r.l.r.l.ok :=
  Work.join start.l.l.r.l.r.l.r.l.r.l.r.r.l.r.r.r.l.r.l (by decide +kernel) part_llrlrlrlrlrrlrrrlrll part_llrlrlrlrlrrlrrrlrlr

theorem part_llrlrlrlrlrrlrrrlrr : start.l.l.r.l.r.l.r.l.r.l.r.r.l.r.r.r.l.r.r.ok := by
  apply Work.checked _ 0x1df413f0b6707e23f26374cec60e7a60759b339807f85a81ccb36c39c73a0e6c7380
  decide +kernel

theorem part_llrlrlrlrlrrlrrrlr : start.l.l.r.l.r.l.r.l.r.l.r.r.l.r.r.r.l.r.ok :=
  Work.join start.l.l.r.l.r.l.r.l.r.l.r.r.l.r.r.r.l.r (by decide +kernel) part_llrlrlrlrlrrlrrrlrl part_llrlrlrlrlrrlrrrlrr

theorem part_llrlrlrlrlrrlrrrl : start.l.l.r.l.r.l.r.l.r.l.r.r.l.r.r.r.l.ok :=
  Work.join start.l.l.r.l.r.l.r.l.r.l.r.r.l.r.r.r.l (by decide +kernel) part_llrlrlrlrlrrlrrrll part_llrlrlrlrlrrlrrrlr

theorem part_llrlrlrlrlrrlrrrrlll : start.l.l.r.l.r.l.r.l.r.l.r.r.l.r.r.r.r.l.l.l.ok := by
  apply Work.checked _ 0x766c76a31b363986cd8d94d9b1b286b63b2d918d9b1da8c366c6a9b36365035aae52d6a9a0e9d19b4ab952d956d2a48e71b6368e5a9a366c6cc6d86ce36535a81b3635972b486b358d9ad0cd572ac90dd47a1b8e7506cd686c9ab4b95a4ad96b250eeb4635b1d33b18c35cc6c6cd8d9b10f4c6e673186d8d6c6cd8c0d9ab1ac6cd8d681d55b2a66ccd54d511e4d9b1b3631ce3661b3635a4d96c86b63a676318d9b1cd8c366c6b626ce35a41b2b52d59b29a0e9d19b2ae54b655b2a486ea3d4358d35a59b4a69acd359635856ad2e569283655ca99b2b30
  decide +kernel

theorem part_llrlrlrlrlrrlrrrrllr : start.l.l.r.l.r.l.r.l.r.l.r.r.l.r.r.r.r.l.l.r.ok := by
  apply Work.checked _ 0x739f306f81b8dc3b64e0f387ac7900ecd86cd8e9e30e71d86e38f300ef5ac0fd01f4c78798d8e71b8738c1d9b0ec7639c603cd335a39a6d1ad01f76380fd03676cc6d906f66c36cc03b3b1c6c7389ce36364399ce3639c639c6c73881b669b35803af63cd60f1c074e7cc1be07b1c793878ed83b31d006f636b39c60dd60e7346b51b68da0373d9b380df601f31c79c3639c6e1b0771cc3b1e63603b4cd68e69b46ad0039e61cf0765b307599b34d0d1cce70e71d835b2d90d9c6cb6468799ac74d8333b36366c1a6ca1e2f334e60f38e39c6239d873c1d96cd0759a6cd34343cce631d1d9ac7335a0cc0
  decide +kernel

theorem part_llrlrlrlrlrrlrrrrll : start.l.l.r.l.r.l.r.l.r.l.r.r.l.r.r.r.r.l.l.ok :=
  Work.join start.l.l.r.l.r.l.r.l.r.l.r.r.l.r.r.r.r.l.l (by decide +kernel) part_llrlrlrlrlrrlrrrrlll part_llrlrlrlrlrrlrrrrllr
