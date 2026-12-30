module

public import PeakReview.Proofs.MixM6.Part0003

/-! Mixed root 6, leaves 70618 through 88442 of the proposed subdivision.
The unsigned trace checks both children even if an earlier guard could have closed their parent. -/

@[expose] public section

namespace StatePeaks.Proof.Mesh.Fast.M6

set_option maxHeartbeats 40000000
set_option maxRecDepth 32768

theorem part_lllrlrrlrrlr : start.l.l.l.r.l.r.r.l.r.r.l.r.ok := by
  apply Work.checked _ 0x1bb1d83b836c6d86e1d36c360d9b636c1ba7606b6366c39c36c6d87380ece7079b0766c6cd86cd8d9b03b36366c366c6cd80766c6cd87398d9cc366b403c5b3636c1dc38e6d1b1b36073a3636730eb635b079c0ed8738d8766c6cd86cd8d9b03b36c00f38761b3875a6b61acd6c0ee36c0eda1b58ea1e3981f60cd9b1b361b36366c0f66c1eb606b598d6b236c6d0da9b51b368073363ce1c7383b36366c3671878b66c6cd86cd8d9c00d9b1b16b635a26cd8b66c46cd8d8b66c6c4d9b1a5ad3621b32d9a4d5b2356b26ad40
  decide +kernel

theorem part_lllrlrrlrrl : start.l.l.l.r.l.r.r.l.r.r.l.ok :=
  Work.join start.l.l.l.r.l.r.r.l.r.r.l (by decide +kernel) part_lllrlrrlrrll part_lllrlrrlrrlr

theorem part_lllrlrrlrrrl : start.l.l.l.r.l.r.r.l.r.r.r.l.ok := by
  apply Work.checked _ 0x1ce36366c35a6d86c6cd8d8399b1b361b636c35a366c6c0da71e6d0cec61b3639b636c1a79d0d035a6c366c6d86cd8db06cd8db0d9b1b360738e668e71d8ce606ce39c399cc0d69b361b46d8d86cd68d68da6c1b36366c35b48d69ad86d0d9b1b361b4b5e311ad366c35a06e366c6cd8336b6366c18e6d1b36366c19cd9b1b3608da6b986cd8d9b069b366c6cd8346bc63c6763c0d678b1cb3b1720d36d1b36366c181b27363b0e6c760db1b1b361b63639b03b61789dad0bc46d69ad833b8639ad8d9b0676d0835a6c0
  decide +kernel

theorem part_lllrlrrlrrrr : start.l.l.l.r.l.r.r.l.r.r.r.r.ok := by
  apply Work.checked _ 0x6d8d8d9b0da6c7360d9c6c6cd86cd636369b039c78b4738ee19c8366c6b436c761d8f073636c39b1d81b358e66b06cd98d6c0d9b1d87363b06b63639b0da6c6d81dac2f13c5a39b36366c1766b426d66cd82f5106c9d8ce4ec787638359b1e2d3968369c0
  decide +kernel

theorem part_lllrlrrlrrr : start.l.l.l.r.l.r.r.l.r.r.r.ok :=
  Work.join start.l.l.l.r.l.r.r.l.r.r.r (by decide +kernel) part_lllrlrrlrrrl part_lllrlrrlrrrr

theorem part_lllrlrrlrr : start.l.l.l.r.l.r.r.l.r.r.ok :=
  Work.join start.l.l.l.r.l.r.r.l.r.r (by decide +kernel) part_lllrlrrlrrl part_lllrlrrlrrr

theorem part_lllrlrrlr : start.l.l.l.r.l.r.r.l.r.ok :=
  Work.join start.l.l.l.r.l.r.r.l.r (by decide +kernel) part_lllrlrrlrl part_lllrlrrlrr

theorem part_lllrlrrl : start.l.l.l.r.l.r.r.l.ok :=
  Work.join start.l.l.l.r.l.r.r.l (by decide +kernel) part_lllrlrrll part_lllrlrrlr

theorem part_lllrlrrrl : start.l.l.l.r.l.r.r.r.l.ok := by
  apply Work.checked _ 0x7a8b4d8ea6cb66c17a89ac36c7869a6cb668d6ccd43a9b0f18d99c90d96b346abc650
  decide +kernel

theorem part_lllrlrrrrl : start.l.l.l.r.l.r.r.r.r.l.ok := by
  apply Work.checked _ 0x1cd69b360bb13d1635ac6cd8d9b074c6d9ad09cd5b342f10f16d8f06cd8d9c351e3a6b60f0da9ba1d8356a9ad46cd86ce340
  decide +kernel

theorem part_lllrlrrrrr : start.l.l.l.r.l.r.r.r.r.r.ok := by
  apply Work.checked _ 0x763c363b1d87638366c6cd8393578cd1b36366c13a9b34d9b05d5b34239b1d86d8ec1b3636c366c7606cd8e66b41ad361d8e3c63b1e1d8e0d9b1b360d69d078e34db1d878c366c6b4d8393573346cd8d9b043a7b1c1cb636e1e1cc1ce9b606cd366c3a9e66436a6e06ab66c64d5aca36a6d4366c6cc1cb9b1d83ba1e1b68d8e6c0dd1b1cdd079c386d8cdc39d86c3acd9b0d66cd81da6d00f89b6c781e33639cc6e1d8c0d9b1ccd8766c7386a36cd8d9b0d9c7301b34d9b0ea766c6c680d9b1b16cd8d89b3632da6c472cb671a4d56cd321b54da8d9b00
  decide +kernel

theorem part_lllrlrrrr : start.l.l.l.r.l.r.r.r.r.ok :=
  Work.join start.l.l.l.r.l.r.r.r.r (by decide +kernel) part_lllrlrrrrl part_lllrlrrrrr

theorem part_lllrlrrr : start.l.l.l.r.l.r.r.r.ok :=
  Work.join start.l.l.l.r.l.r.r.r (by decide +kernel) part_lllrlrrrl part_lllrlrrrr

theorem part_lllrlrr : start.l.l.l.r.l.r.r.ok :=
  Work.join start.l.l.l.r.l.r.r (by decide +kernel) part_lllrlrrl part_lllrlrrr

theorem part_lllrlr : start.l.l.l.r.l.r.ok :=
  Work.join start.l.l.l.r.l.r (by decide +kernel) part_lllrlrl part_lllrlrr

theorem part_lllrl : start.l.l.l.r.l.ok :=
  Work.join start.l.l.l.r.l (by decide +kernel) part_lllrll part_lllrlr

theorem part_lllrrlllll : start.l.l.l.r.r.l.l.l.l.l.ok := by
  apply Work.checked _ 0x6b4d69a359ad3439c366c4d5b4726b4da346d4da1cda363a740d5acd1ad68731b3a26cd68cd9ac63566b0da9ac69d380
  decide +kernel

theorem part_lllrrllllr : start.l.l.l.r.r.l.l.l.l.r.ok := by
  apply Work.checked _ 0x72dc4e66e2d839b471b8b1acd8db0d9b16e20d65ad346b5a60d5ab4d1acb659ca60e6b91ad3716c1ad64da1cda34374e1d61ccd96a39c1ad35a39c4d69ad1b21d4e8d9b2d1d60da9b26b33641ae4e5cd8e0db1c736386cd8dc3a6e20d69ad1cb93626b4d4d5a9b10d6ad46b4d66b06ab664d6ca0359b1b86cd8b91ab4d9b173486acd9b16c8d9ab641ad4e872b4b59b29356a5b35621b8b4e6c5b1b439c59b1b2b64e5a0e636b1b95846cd68d8d9b0d9ad19b330d9ab1b1b3631b2cd58366c6e1ccd91b36a721b35a4d986b4cd9a4d5a1ab5366366636b2700
  decide +kernel

theorem part_lllrrllll : start.l.l.l.r.r.l.l.l.l.ok :=
  Work.join start.l.l.l.r.r.l.l.l.l (by decide +kernel) part_lllrrlllll part_lllrrllllr

theorem part_lllrrlllr : start.l.l.l.r.r.l.l.l.r.ok := by
  apply Work.checked _ 0x1d33b13672374b91c75386e35ac5b23536c7581b4d58db435a6cad46b5a036b4d96c87596cc836696b49b5936c8cd9b1b0d9b16cd81ce2d936a5b46cb1b2da3581ad96c8d996b20d69c7538d6b4758366c1d5b23c1ccb64da69b1b34d835674e8365b26ad40
  decide +kernel

theorem part_lllrrlll : start.l.l.l.r.r.l.l.l.ok :=
  Work.join start.l.l.l.r.r.l.l.l (by decide +kernel) part_lllrrllll part_lllrrlllr

theorem part_lllrrllr : start.l.l.l.r.r.l.l.r.ok := by
  apply Work.checked _ 0x1b36366c366c6e2d3658359ad86b668366c6cd86cd8d66c1b5a36b40d9cb1b61cb4d6c5b88d6b41ad8e8d9b1d606e2ce58e5a9cda2e439d1726e2c6b52b6539b615b8a0d9b1b361b363959ac0359b1ce2e4dc5872cd35a6ad06d68dac1b34d966b0d69b2b395836b1b06b4d95a8d69ad0d69ad1ad0d66b1ad61acd63583a715ca738ad46b2b6536c6b4573286cad4e715b28d69acad506cd3569cac3569ad35600e716c9b39d0dc36ad1b56846cb535746b4731b58ea20da6b46d63686e2d9c1cb5c935a5b8b948da6d0d9b616c86b535ac8d9c39c5cc365a9738b8e71626cad4ba6972738b446b535a86d68d72b42e7106b69c5cc8dce2d40
  decide +kernel

theorem part_lllrrll : start.l.l.l.r.r.l.l.ok :=
  Work.join start.l.l.l.r.r.l.l (by decide +kernel) part_lllrrlll part_lllrrllr

theorem part_lllrrlrl : start.l.l.l.r.r.l.r.l.ok := by
  apply Work.checked _ 0x1b638ec6399cc39d873c1ad368d6c740d66c7369c9cd0da6d03a674c6cd86cd8e99b835b1d1ad8ed01acda734e61ad03696cd89d691ad2d9cc70eb4c0e6b4d5a8d5a9ab506e37078d66cd1aad69a83ce0735a6b1ad89ad35a36c439b3935c83673a1acd8d9a4d69ad1b3621cd9a9b35901b8e9b90d669ab586b4cd69ad035b1ae60e6d86ccd69a8d5ad306e3a60d9ce1ad35a36c4d69ad1b621b363727390739e435a6b46cd8c6ad35a359b10e6e1ab35a4d699b34806e39c2d9b1369b467638369b46b4d5a1b86cd89cd369c8db4371d3a1ba00
  decide +kernel

theorem part_lllrrlrr : start.l.l.l.r.r.l.r.r.ok := by
  apply Work.checked _ 0x1b36366c366c6cd8371ce8366c6cd86cd8d9b06b4d68d69ad80d6c6b61ad8d6c1ce39c1b36366c366c6cd835a6b46b635b00d9b1b361b36366c1d368d69ad06cd8d9b0d9b1b360d69ad1acd681ad8d6c366c6d83a71b4e8366c6cd86cd8d9cb06cd8d6c366c6cd80365ce26d8b66c4738b99366c5b37420d9b1ad3668d69ad06d9b06e370d9b0f4e861b36359ad1b5a0d6cd8369ae46cd86e3630732cd9b85b388d966d6368b9c40
  decide +kernel

theorem part_lllrrlr : start.l.l.l.r.r.l.r.ok :=
  Work.join start.l.l.l.r.r.l.r (by decide +kernel) part_lllrrlrl part_lllrrlrr

theorem part_lllrrl : start.l.l.l.r.r.l.ok :=
  Work.join start.l.l.l.r.r.l (by decide +kernel) part_lllrrll part_lllrrlr

theorem part_lllrrrllllll : start.l.l.l.r.r.r.l.l.l.l.l.l.ok := by
  apply Work.checked _ 0x6d32e53b36366c1da35a6b46cb641b36367439ad8d681b5a7343ad4d906b4cec66c6cd274e398d50ee8d80d59b35a359b0e7360d69d66c1bcc0db34d4d46b3a1d8e0366b2d9a4731e31b3634d86cd9a5b348d98e6366c69b06b362d66c4e65cc8b69acd866356a6d16a366c5b3626cb645acd8d66c2d1ab535a2d940
  decide +kernel

theorem part_lllrrrlllllr : start.l.l.l.r.r.r.l.l.l.l.l.r.ok := by
  apply Work.checked _ 0x1b339d1ad35b06ce70366cd8d9cc1b66cd035a9b3639b0e6c7606cd9b31b3360799b1b30d9b1b303b866d31b9ad0d8d66a7035b1c6cda1b6369ad07635a6b43c6e076366b1acd435a71b3a0e73a1b2d64d5a876369ad01b8e730d9ac6b350d6c6cd60dc6d35b06ad4d5a87370da6d036ce63671d81e6b606ccd3568d669ad0d69ad16d35a2073638d9b1b8371b35a1cd8736366c0db1b31cd878d8c6e39c36c6cc39b1cc9e34035a6b16b3589b362d9b116b2d9936696cd226b2d64d97322d9ab511b358b66c4d9c5ce22d996cc9b362d9a44d65ac9b2d916cd5a886b32d5a99355b32355ad326ad940
  decide +kernel

theorem part_lllrrrlllll : start.l.l.l.r.r.r.l.l.l.l.l.ok :=
  Work.join start.l.l.l.r.r.r.l.l.l.l.l (by decide +kernel) part_lllrrrllllll part_lllrrrlllllr

theorem part_lllrrrllllrl : start.l.l.l.r.r.r.l.l.l.l.r.l.ok := by
  apply Work.checked _ 0x1d3b687c1dac3d06d98ecd9c0e9ad8e67036766cc1cecd9c00e6bc4f368787366ce0ed8035a6b62d6b11ad35c86cd68dc46b4d9b16cd88d69c366b4721ab4d9b16cd88d69b2e435b2d91ce235a6cd8b66c46b4d86cd68d906cd8b66c4d6c5b36234d96b49ab691cc8d9ac5b3626cd8b66c469b2d9a4e5ad88d4366c5b3626cd8b691a6b62d6c4d9b16cd88e7191b362d9b136717323366c5b3626cd8b6711a80
  decide +kernel

theorem part_lllrrrllllrr : start.l.l.l.r.r.r.l.l.l.l.r.r.ok := by
  apply Work.checked _ 0x78db63c1b9ad83e03b43c66ce6d0f06b63c39c6e1b37406e369ad0e6c3ce1b8d8369d86cd8e1b8d9d0735a6b60ee01cd788e5b89cd8e366c780366c5b3626cd8b66c45ad8b5b1366c5b362346cda2d9b44d9b16cd88b66c5b3626cd8b66c461b362d9b1366c5ce22d6c5ad89b362d9b11a366c5b3626cd8b66c45b362d9b1366c5b362341b38b99362da5cd26ad1365a996ccb64d88d96996cb9349acad96a640
  decide +kernel

theorem part_lllrrrllllr : start.l.l.l.r.r.r.l.l.l.l.r.ok :=
  Work.join start.l.l.l.r.r.r.l.l.l.l.r (by decide +kernel) part_lllrrrllllrl part_lllrrrllllrr

theorem part_lllrrrllll : start.l.l.l.r.r.r.l.l.l.l.ok :=
  Work.join start.l.l.l.r.r.r.l.l.l.l (by decide +kernel) part_lllrrrlllll part_lllrrrllllr

theorem part_lllrrrlllrll : start.l.l.l.r.r.r.l.l.l.r.l.l.ok := by
  apply Work.checked _ 0x1b8da6b3583669a6e38d9b1b0d6c439ad3439666cd636364d44d698da732cd61b3566c1b636c366c6cd8366c4e746b636c1b3621d3a399e31b27336c6c35906ad368d9b1b361b36361b26cd8d6c366c6cd836439c6ab5921b2e58d683669a738d8d9b46b4346b34ce69b1ad3461ad32d6961b3636352b59949a6cd8d9c366b1acd60d35a6cd86cd366c1a3669cd1b33585b36366c2366738c65b338d9a6cd8326b358ad6c6b450d9b1b361b363615b33668d99b30a6b4d62b5a6c51b334d4b666cc6ccc4b596cd2434371b31c6c9b4cd1acd7263365b36268da6355aa9350
  decide +kernel

theorem part_lllrrrlllrlr : start.l.l.l.r.r.r.l.l.l.r.l.r.ok := by
  apply Work.checked _ 0x738e6760dc6b60d9b5a1b34cd9cc6d06e374703667330e66c738e6c61d6c3b360735b0ec75b01cd9b30e71b63a0d9ce1acd686d8d69ad03b46d9b06d34db1b481ad35a35a7435a71ad3680d9b19b631ce3663399b3861ad2d9b18d9a5b36306cd33671b3868d99b19b36366c3435ad1c6ad9a341b361b6368f1b35a0d9b361c6cda360db1b1b635b06cd8d366c68366c6cd8d86c9ce369ad83991b3639c6c34d9b1b35861b36634e71ce386c8d9b31a6ccd9b0d035d31b40d9b1c6d26b1b39d0db0e71b3687360e5c9a72e4c1ae4d56cd88d6b0d5ac4d4e67346cd8cd9b1a1ad359ac1cae9935966cd8cc3666b4d81acd35680
  decide +kernel

theorem part_lllrrrlllrl : start.l.l.l.r.r.r.l.l.l.r.l.ok :=
  Work.join start.l.l.l.r.r.r.l.l.l.r.l (by decide +kernel) part_lllrrrlllrll part_lllrrrlllrlr

theorem part_lllrrrlllrr : start.l.l.l.r.r.r.l.l.l.r.r.ok := by
  apply Work.checked _ 0x7b0f83e7037c23e8c7e387a6c0369c73cc399c9ce3671ce039cce435b871b26d366c6c6c84f16e36c6b60dba074e39c738e1b8da6b01d3b0d6c6e0e9d3983d3a1b36366c366b1b341b6358da73603999a6cd987366c6c6d23cc6cd366c3669b4006d9d874d9cc1d61b59b33420
  decide +kernel

theorem part_lllrrrlllr : start.l.l.l.r.r.r.l.l.l.r.ok :=
  Work.join start.l.l.l.r.r.r.l.l.l.r (by decide +kernel) part_lllrrrlllrl part_lllrrrlllrr

theorem part_lllrrrlll : start.l.l.l.r.r.r.l.l.l.ok :=
  Work.join start.l.l.l.r.r.r.l.l.l (by decide +kernel) part_lllrrrllll part_lllrrrlllr

theorem part_lllrrrllr : start.l.l.l.r.r.r.l.l.r.ok := by
  apply Work.checked _ 0x6d723678cec439c6c6e36d8361b368f0da74706ce9d839c36cd8db186e71b1b363606d36835a9ad4735a1ad356a366b403b356a6b36603b62d1db16c87399cc33ac4d69ad19ad235a738e706cb39c7381cd687668e71c8e46cd68cd9b181e5a0d71c6e31ace3591b35cc6d83c70e66da3a366d1b60eb19b358ec06d68d6835a6b46cd686b4d68d9ad035b6387986d33ac66cb1ccd60e7681ad35a36b435a6b46d680735b4cd9839ad99b206ce70bc4d96c9cce39c1b2d4d9b1b30735a1ce39c366c3986d368d8d9b1b0367385ac9b2d3566c365a9b360d8d9ab1b0d69b1ad3603b2d91d96c80
  decide +kernel

theorem part_lllrrrll : start.l.l.l.r.r.r.l.l.ok :=
  Work.join start.l.l.l.r.r.r.l.l (by decide +kernel) part_lllrrrlll part_lllrrrllr

theorem part_lllrrrlrllll : start.l.l.l.r.r.r.l.r.l.l.l.l.ok := by
  apply Work.checked _ 0x6b6366c366c6cd839b46cd5a0da6b46ccd8366c6d1ccd686b4d66c359b1acda06cdc369b0d9ad0366c6cc6ccda61ad359b0d66c6b3681b39b43670da6b41b34d6359ac359b46c6ce0e6d1b4d6c1b389b36c36700d6c9d0db1b61b86cd8e706b4d64d696b62369ae4366c6b4d681b364d96b48e9b4366d1d36835a5a9ab46b535687363366c41a3666c7361b31d8e6c39b46c3c6ce1cc1ce36366c3719a3673686b4d68736361b36d0d9371b01ad4e8738b6366c6e1ac366c71b1b8cd9b0e5a0d0
  decide +kernel

theorem part_lllrrrlrlllr : start.l.l.l.r.r.r.l.r.l.l.l.r.ok := by
  apply Work.checked _ 0x6da369ad0e70d9b1ce0d69b361b36346d8d9ad078b66c0d69b361ad346cda1cb9c1ad35b2369ab46b4d66c0e6c66c82e5b26cda38d9b1c1ce2d935a6b46c6b604dc66c6cd8e70d8738cd8e5ce1ac16d968db2d08
  decide +kernel

theorem part_lllrrrlrlll : start.l.l.l.r.r.r.l.r.l.l.l.ok :=
  Work.join start.l.l.l.r.r.r.l.r.l.l.l (by decide +kernel) part_lllrrrlrllll part_lllrrrlrlllr

theorem part_lllrrrlrllr : start.l.l.l.r.r.r.l.r.l.l.r.ok := by
  apply Work.checked _ 0x1adc4db19b8e637039b19b8d8dc1b6369ad0e6c366c6cd80d36e46e4dc5cd884e9e2e6c61cb4e6c71b6074c6e36b4236c66e39b43706ce9d0db0da6b61ad8c6e39b407368da6b60e6e0d699b1b8db40d6c6b61b36366c1ce8d69ad81b36c369ad1b01b3366c356cc1adc4e6e1c6cd8dc0e6c66cd8e1b68d9ad0e6c366c74da03a9d072e6c70e6e1c6cd8e6c0d9b8786e707368da639b0ec60d9a6cd86ccd98369cb711cb7139b19b81ad4e80
  decide +kernel

theorem part_lllrrrlrll : start.l.l.l.r.r.r.l.r.l.l.ok :=
  Work.join start.l.l.l.r.r.r.l.r.l.l (by decide +kernel) part_lllrrrlrlll part_lllrrrlrllr

theorem part_lllrrrlrlrlll : start.l.l.l.r.r.r.l.r.l.r.l.l.l.ok := by
  apply Work.checked _ 0x6cb4d997322d96c9acb6644d69ad16b4d688b56a5ccb4d9973226b4b5a6b444d99729ab45b32d993665b3226cd2d69b116ad34d5a9ab0b56cc48d5b26cb6645ab5356b226d35a2d9b445acb64d996cc8b65b26b2d99135a9ad16b4d6889acb664d996cc8b56c9ab59135a6c5b4d88b665b326ccb645acb664d65b226b4d8b5a6c443665b326c5acb664d89ad2b591b32d934b665cc9b13595ad320
  decide +kernel

theorem part_lllrrrlrlrllrll : start.l.l.l.r.r.r.l.r.l.r.l.l.r.l.l.ok := by
  apply Work.checked _ 0x6d35b0d9b1b360dc735a0f1b4e86cd8366c6cd873639ac1b4d6c35b1b36076d0d9a6cd86ccd66c0f1b4da0367346d35a6cc1ad366c35b41cdb0d6c9b50f1b073a35e31cb60d9ac6b4d61ad3635a6c0e73686cd6359ac0db46b4dc6c1b36366b43666ca1cdad0d96cd1ab500
  decide +kernel

theorem part_lllrrrlrlrllrlr : start.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.ok := by
  apply Work.checked _ 0x1b3639ce0e9cd8d86d8d746b40d9b1b361b53a6cd03b5b06cd8d9b0d9b1b3607c365b346ad9a03e31ce38e6d187a6d8366c7386b358da6c06ec70d9b1b1cb4d83c74d6c1b36366c366b1b35a00e9b9873363986b4d8d69ac359ad1ad06e8d69e3370366c6cd686b34d69ac0735b0d66c366c6ac6b60dc735b06ccd9b0d96c81cf0ec71b27b0d6730371cd86b1b346cd349ad98d6399cc6b0e69b1b361b1acd341b34cd9354d95ccd31b2b5900
  decide +kernel

theorem part_lllrrrlrlrllrl : start.l.l.l.r.r.r.l.r.l.r.l.l.r.l.ok :=
  Work.join start.l.l.l.r.r.r.l.r.l.r.l.l.r.l (by decide +kernel) part_lllrrrlrlrllrll part_lllrrrlrlrllrlr

theorem part_lllrrrlrlrllrr : start.l.l.l.r.r.r.l.r.l.r.l.l.r.r.ok := by
  apply Work.checked _ 0x1ce35cf073703c74d78c0d9b1cd86d9b0d8d9b06e4d6e0db19b1bc360366e31cd8dce1b81b638d9b1c366c7361b36366c035cc6d86d9b0735a3661cd9b0e6730e7078ce6c783666cd8db0369cc6d1ad9b06b4e3981ccd3c6c730f31b5a35b035b3706cd366c35a1b6356837361ac6b3661ccd3c67235b6386cd363601b38e364d6db071b38e0e6726cd68da35a46cd63a6cd0f386cd1b6803b85b8da6b60e6e06b99a38da6b61ccd8dc6c1b8d9b4074dcc35b6386d9b0f0369cd0e66c6e361b70d8d66b06cda35a78cd80f871b1cd8d86b35a1b36366b0d9cb46b66c0d6c6cd86e36366c00
  decide +kernel

theorem part_lllrrrlrlrllr : start.l.l.l.r.r.r.l.r.l.r.l.l.r.ok :=
  Work.join start.l.l.l.r.r.r.l.r.l.r.l.l.r (by decide +kernel) part_lllrrrlrlrllrl part_lllrrrlrlrllrr

theorem part_lllrrrlrlrll : start.l.l.l.r.r.r.l.r.l.r.l.l.ok :=
  Work.join start.l.l.l.r.r.r.l.r.l.r.l.l (by decide +kernel) part_lllrrrlrlrlll part_lllrrrlrlrllr

theorem part_lllrrrlrlrlrl : start.l.l.l.r.r.r.l.r.l.r.l.r.l.ok := by
  apply Work.checked _ 0x6b4d68d69ad0e66c2d69ad1ad35a1b36366c1369b1b4d86c5b32d9b136235a6b46b4d686cd16b4d68d69ad0d9c73826d36369b0d2d9b16cd89b10da9c6d4e0
  decide +kernel
