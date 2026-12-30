module

public import PeakReview.Proofs.MixZ22.Part0025

/-! Mixed root zero, proposed leaf ranks 20740062 through 20761630. Every instruction is checked by kernel reduction. -/

@[expose] public section

namespace StatePeaks.Proof.Mesh.Fast.M0

set_option maxHeartbeats 40000000
set_option maxRecDepth 32768

theorem part_llrlrrrllrllllrll : start.l.l.r.l.r.r.r.l.l.r.l.l.l.l.r.l.l.ok := by
  apply Work.checked _ 0x6ccd365b0b65a6cb644d673345acd9688b7931ae5a7905b5a70d6b4d68274dd30ba6da611365cc6cb9c1c6cb93665c8c7334d9730cd96c6cb64616cd69b90d6cd6836356b4e5a1ad9ad070de4c6b969e41c6d69c35ad35a0c2399a6cb61ccb535b21ad63566cb41ad1b5a70d6b4d682d6b3686cd69ad04e9b5a616d8dad3086cb98d968d6c6b13666ccd1b2d4d96c83699b4c35ad3a1ad9ad06ad69ad0d6c86d374c35ad386b66c41b2d904d6b16b589b363916cda8b74539b173621acd5a2d59b2d135ac5ad622e9ba616d35b4c26cda8dd111ad62d5ac4e9748dd16e89cb90d5a6cb45acd98a6ad62d6b146d35ad382db1ad69c13745ba208
  decide +kernel

theorem part_llrlrrrllrllllrlrl : start.l.l.r.l.r.r.r.l.l.r.l.l.l.l.r.l.r.l.ok := by
  apply Work.checked _ 0x1b638ce65b31b2e6463999b3365b08d66cd16b366689ad8b5ac4356cd8db0b46b6c7161b4cce9c6c6cb9c18e59b34d96c302d996c6cd8b991b33635b309ad6359b3446d33986ad365b0b569b32d44d6b16ad621ce36639c7382d5b361acd1399a6cb986ccd366c6cc2366c5a6b62d0e65b1b362d91b33635b309ad63569b2d41b4cda604
  decide +kernel

theorem part_llrlrrrllrllllrlrr : start.l.l.r.l.r.r.r.l.l.r.l.l.l.l.r.l.r.r.ok := by
  apply Work.checked _ 0x6cb635a8e4d9b16cd89ce2e711b360d5b1ad1a738b5a6d0e717388da0e9d1b386ce7071ad35a366c35a6b46d360c74cd8d9cc3369c6c6b4d68d9860e66cd8db09ad96c9ad906e636ce06b638e4e716b4d86cb9c46b60db19a738b66c365cc8da02d9b16b4da1b362d9b11acd9b0e666a26d38e4d69b46d30d9b16cc9b362d9b106ccd369c730d9b16ce1b362d90d6b1ccd3997301b36366c3671b382e666d38d1cce6136716b4da1ce2e711acd9b0d99b08d9b17386cd8b6706b663589ccd369c730d9c5b31b362d901b62d36968e59cb0d5a6ad1b4b4da5a04
  decide +kernel

theorem part_llrlrrrllrllllrlr : start.l.l.r.l.r.r.r.l.l.r.l.l.l.l.r.l.r.ok :=
  Work.join start.l.l.r.l.r.r.r.l.l.r.l.l.l.l.r.l.r (by decide +kernel) part_llrlrrrllrllllrlrl part_llrlrrrllrllllrlrr

theorem part_llrlrrrllrllllrl : start.l.l.r.l.r.r.r.l.l.r.l.l.l.l.r.l.ok :=
  Work.join start.l.l.r.l.r.r.r.l.l.r.l.l.l.l.r.l (by decide +kernel) part_llrlrrrllrllllrll part_llrlrrrllrllllrlr

theorem part_llrlrrrllrllllrrl : start.l.l.r.l.r.r.r.l.l.r.l.l.l.l.r.r.l.ok := by
  apply Work.checked _ 0x6b58ad6b14d9b1728d9b45ba29b62e50d66cc5b335689ad62d6b1174dd30ae9ba614d9b45ba2835ac5acd5a274b6916e8b744e5c89ab365a2d5a6cb5135ac5acd588bb1b6985b635ad309ba2dd110da5a9ad1cb9361b362e53696d236c5ca72e41ad362d69b0e96d26b45cb93620
  decide +kernel

theorem part_llrlrrrllrllllrrr : start.l.l.r.l.r.r.r.l.l.r.l.l.l.l.r.r.r.ok := by
  apply Work.checked _ 0x6d336366c5b4c335a6c6cc6cd8b5a6c18d66ccd16ccd96c2359b3345b3366689ad8b5ac439c5ad361ccb9c46d1b362d9c4d9b16cd88e1ccb6365cc8cd996c9b362d99186d33635a6d1b30cda6c6c6b4da3661359b3345b33666c20b665cc6cd8b6646b98d589acd9a3569b32d41cb46b36668d99a6ccb98369ad60d86cd8b5a6c366c5b3623569cccd136669b32e61b336366c6cc2366b19ad8c3699b1b38b661b38b64d5b321ab668d5a6cb506b4135ac5ad626cd8e45b362e53696a1acd968b569b2d44d6b16b588b5ac5ad626cd8e446ad68b59ab44e96d2396d26b43569b2d45acd99a29ad62d6b146ad62d66ad13a5d208
  decide +kernel

theorem part_llrlrrrllrllllrr : start.l.l.r.l.r.r.r.l.l.r.l.l.l.l.r.r.ok :=
  Work.join start.l.l.r.l.r.r.r.l.l.r.l.l.l.l.r.r (by decide +kernel) part_llrlrrrllrllllrrl part_llrlrrrllrllllrrr

theorem part_llrlrrrllrllllr : start.l.l.r.l.r.r.r.l.l.r.l.l.l.l.r.ok :=
  Work.join start.l.l.r.l.r.r.r.l.l.r.l.l.l.l.r (by decide +kernel) part_llrlrrrllrllllrl part_llrlrrrllrllllrr

theorem part_llrlrrrllrllll : start.l.l.r.l.r.r.r.l.l.r.l.l.l.l.ok :=
  Work.join start.l.l.r.l.r.r.r.l.l.r.l.l.l.l (by decide +kernel) part_llrlrrrllrlllll part_llrlrrrllrllllr

theorem part_llrlrrrllrlllrl : start.l.l.r.l.r.r.r.l.l.r.l.l.l.r.l.ok := by
  apply Work.checked _ 0x6cd8d2ea746c6d6c998db64c87336399b04d965b53a374a750e71ce08e70d69d68cba6466ad9a761335ace898d6b647646b5a356c85b65a3b236b46b642359b1b3638b35b1d8505acd96c8cdae25b709d3a3a6d42d9b846cd8d6c9d916ce2098
  decide +kernel

theorem part_llrlrrrllrlllrr : start.l.l.r.l.r.r.r.l.l.r.l.l.l.r.r.ok := by
  apply Work.checked _ 0x1d38ea7439c730b6995ce398d9ce0a732b669b36146cb6365b22d96a6ccb644d66b45acd5a21ad9b1b6136d8e239c395738e636730a72ad9a6cd8504e674e1b3616ab66b14d6ca35c5ad6272e437329b546ad5a6ad44d6b6208d36ad36a26d67446ccb6a6b644d96da21b38d6c996cc856ad365a2d66cc535ac5ad62369ad9916d35b226da2dc43669b615ccd39c6c29acda2b59b3451ad9b1356cd88b5b326ad9b1136a6b6645b535b3220a6e53a8d9726b4399b2b50ae5729ab51cb93586b8ad6b14e5728dd15ba29cae5050
  decide +kernel

theorem part_llrlrrrllrlllr : start.l.l.r.l.r.r.r.l.l.r.l.l.l.r.ok :=
  Work.join start.l.l.r.l.r.r.r.l.l.r.l.l.l.r (by decide +kernel) part_llrlrrrllrlllrl part_llrlrrrllrlllrr

theorem part_llrlrrrllrlll : start.l.l.r.l.r.r.r.l.l.r.l.l.l.ok :=
  Work.join start.l.l.r.l.r.r.r.l.l.r.l.l.l (by decide +kernel) part_llrlrrrllrllll part_llrlrrrllrlllr

theorem part_llrlrrrllrllrll : start.l.l.r.l.r.r.r.l.l.r.l.l.r.l.l.ok := by
  apply Work.checked _ 0x6d2b4e568d59cac367315a6ccd9b0ad46d2b4d7315a0
  decide +kernel

theorem part_llrlrrrllrllrlrll : start.l.l.r.l.r.r.r.l.l.r.l.l.r.l.r.l.l.ok := by
  apply Work.checked _ 0x6d35a56cce4a3674b690da5b360d6cd8cd86d8e85d4e66c26d92d0d99b3196cd8e670c9acd9a32e669b8d8646cd362d71ce1b13729ada45b4d6cc3886b4cd99cc4d99b31ac6cd8d99b0d82e96d26cd8d8b5c7386c41ccd8d9c6c38d7386b9c18d9c69cd8e619b3636365b308b66d86cd86c5ccd9b0e71b0e26b98d9b3832d6d3a1b366d06435a6e361ab6639c6c6d81b34d9b1ad05acd8d9b61b361b839c69b36c366c1b37020
  decide +kernel

theorem part_llrlrrrllrllrlrlr : start.l.l.r.l.r.r.r.l.l.r.l.l.r.l.r.l.r.ok := by
  apply Work.checked _ 0x6b366366c69b366c36c0e5b4c6b366c0d6ccd91ad30d9b5c874d60d99b31b3660e5746d8cd98db361b06e6721b6386b2d371b16b48d696a35a6d1ab06cd8d6c0d9b1b61c9b4da35a6b43973a0d9b06cd8db0e4da6d1ad36874e8e9d06cd81ce363670cd9b1cc6cd8d863a669b3619b3636359ad1cc306b5ce1b0db3635b03c9b660d99a763636346d8cd39d1b31b39c1b01b3635b06d35a3670d9b46cd83996c9b2d0da71a6b4da3986b4d68d69b4366c5ad35a03667331b368e6366c6ce06d3999b38d036cd86c726d3a3670e5ce0d9b1b3611cce4db61b0d5ccc6cd8e635ce00d9b169ccd62e646cb399b16b21ad2d359ac5b23566b4b40da6c0
  decide +kernel

theorem part_llrlrrrllrllrlrl : start.l.l.r.l.r.r.r.l.l.r.l.l.r.l.r.l.ok :=
  Work.join start.l.l.r.l.r.r.r.l.l.r.l.l.r.l.r.l (by decide +kernel) part_llrlrrrllrllrlrll part_llrlrrrllrllrlrlr

theorem part_llrlrrrllrllrlrrl : start.l.l.r.l.r.r.r.l.l.r.l.l.r.l.r.r.l.ok := by
  apply Work.checked _ 0x6ccd98cb66c73314d99b3457334dc6c28e665ae36326d4d748b69ae6143595ccd29b336632d9b1cce191cb64d99b16b8dc3620d99ccc6cd8e70e7381ab663671b1cd8e606cb645b36c3670cb99b361ce3614d731b367056b674366cd8286b371b8359c9ce370d9c6c0d66cd8d82d5972d326cdb0d9b0e2e66cd8738d8640d59ab45ab998a6d358b5a946d9b0da8b6a6b944db31b66c16cd886b3668ae669b8d85359ab45ab998a36a6b6916d35cc326b66c36cd82da9ae5106ccd99a2b99a6ce3614d6b15acd98a369ba615ba635b4e0a6e2b9b450d9c69cd8e616cd8e6365b309b336668b99a6ce36116b98d9b382b5b4e86cd9b414e9ba615b98d6d38280
  decide +kernel

theorem part_llrlrrrllrllrlrrrll : start.l.l.r.l.r.r.r.l.l.r.l.l.r.l.r.r.r.l.l.ok := by
  apply Work.checked _ 0x6b4d68da70d69ad1ad368366c5ad35a1acb5a6b40e99a6d3a361ad35a369c366c5ad3680d9b1ad86cd8d68366c6cc6b368d9c19b363670d66b1b3609b334da71b0b671b1acd8d98435a6b46b4e86cd8b5a6b41b32d9b139996b21b4e8d8d69b474c366c5ad3686cd8b66c41ad36366c35a6b46cd81b4e36369b4730d66b46cd86e366c0d673346d36398d69b46ce03671b1b363680c
  decide +kernel

theorem part_llrlrrrllrllrlrrrlr : start.l.l.r.l.r.r.r.l.l.r.l.l.r.l.r.r.r.l.r.ok := by
  apply Work.checked _ 0x1b4b4da3a635a6b46b4e835a2d69d2d1ad3a1ad35a35a6d06b84da669ad368e986c5ad3a3a635a6b46d3a0e2399a6ce36196ce398da6c738326ad3996a2d99b33450e9d1b4e8738e9d06cd86b4d68d69b4366c5ad35a0d9b074e8e98e674e0d9b0d69cb46b4e86cd8b5a6d06cd816d38d8d69b4730d2d69b46e1ad35a3661b1399a6d38d8716ce39369b1cc320
  decide +kernel

theorem part_llrlrrrllrllrlrrrl : start.l.l.r.l.r.r.r.l.l.r.l.l.r.l.r.r.r.l.ok :=
  Work.join start.l.l.r.l.r.r.r.l.l.r.l.l.r.l.r.r.r.l (by decide +kernel) part_llrlrrrllrllrlrrrll part_llrlrrrllrllrlrrrlr

theorem part_llrlrrrllrllrlrrrr : start.l.l.r.l.r.r.r.l.l.r.l.l.r.l.r.r.r.r.ok := by
  apply Work.checked _ 0x1ad35a369b4366b46cda0d9b0d69ad1b4d686cb66d06b435a74b46b4e86b4d68d69b41b361ad35a35a6b4366c5ad35a0d682d9b1b1b3639865b4da3670d9b46cd8326d38d8da6d1b0d2d69b47386b4da3661b10e71b61ce386b66c361d3a398e6730d69ad1b4da1b2d9b406cd8d9b0d69ad1b36066cd8e3663366c6d86d86366c6c6cd8e619b4da3670d9b46cd8308da6b46cda1b368d9b07368d9ad0da6d81ad3a398d69b474c35a6b46b4d686cd8b5a6b4073336c6366d1b386cd8d9c0d6a74e34da747301b66c36c3acd8369ad1b386cda366c1b2d935683969b363639b06ccda6366d1cc6cd8d9c01acb4d9b1732359b38b643659b362d1acd9681b360
  decide +kernel

theorem part_llrlrrrllrllrlrrr : start.l.l.r.l.r.r.r.l.l.r.l.l.r.l.r.r.r.ok :=
  Work.join start.l.l.r.l.r.r.r.l.l.r.l.l.r.l.r.r.r (by decide +kernel) part_llrlrrrllrllrlrrrl part_llrlrrrllrllrlrrrr

theorem part_llrlrrrllrllrlrr : start.l.l.r.l.r.r.r.l.l.r.l.l.r.l.r.r.ok :=
  Work.join start.l.l.r.l.r.r.r.l.l.r.l.l.r.l.r.r (by decide +kernel) part_llrlrrrllrllrlrrl part_llrlrrrllrllrlrrr

theorem part_llrlrrrllrllrlr : start.l.l.r.l.r.r.r.l.l.r.l.l.r.l.r.ok :=
  Work.join start.l.l.r.l.r.r.r.l.l.r.l.l.r.l.r (by decide +kernel) part_llrlrrrllrllrlrl part_llrlrrrllrllrlrr

theorem part_llrlrrrllrllrl : start.l.l.r.l.r.r.r.l.l.r.l.l.r.l.ok :=
  Work.join start.l.l.r.l.r.r.r.l.l.r.l.l.r.l (by decide +kernel) part_llrlrrrllrllrll part_llrlrrrllrllrlr

theorem part_llrlrrrllrllrrl : start.l.l.r.l.r.r.r.l.l.r.l.l.r.r.l.ok := by
  apply Work.checked _ 0x6ab4d56a36569b4ad0da9ad51acb5690
  decide +kernel

theorem part_llrlrrrllrllrrrl : start.l.l.r.l.r.r.r.l.l.r.l.l.r.r.r.l.ok := by
  apply Work.checked _ 0x1b332ec746c79723c1ccd8748d96c9a6d4dca36d8cc6db198366c73a0e4356d6466d636ce0d8b69ccd84d9721ab4ec665d4c8cd6cd8ec1c6b669d8316b70e366c6cc3670b72761b97235b906cc473362d99b1b3638d840
  decide +kernel

theorem part_llrlrrrllrllrrrrl : start.l.l.r.l.r.r.r.l.l.r.l.l.r.r.r.r.l.ok := by
  apply Work.checked _ 0x1ad9b1d864d6cd36c28d5a65ad8dc326b58cb5b389ab66c4439726b2d6c6690d9b1ce3619738d8d9b1b0a6ce3639c730ad9b1b1b36366146cdb0d9b0cb66cd873361936ce1b366c15ada74366cda0a1b3362d9b1c6e1366c6d871b38dc35b0c2d696cd326cdb0d9b0d8b66cd873361c40db2d4da89d731b446cd8cb6b1ae99136c65ad8d9b0872e35b265b6321b3399a2b669b38d853569b2d16b36628d79326b5b27116e98dad93a0a6d36a2e6e450d9b1ad865b36363671b30a6cd36c2b99a738d851ad9c366cd838b5b4e86cd9b41935e4c9ab5b27116e98d6b64e8280
  decide +kernel

theorem part_llrlrrrllrllrrrrr : start.l.l.r.l.r.r.r.l.l.r.l.l.r.r.r.r.r.ok := by
  apply Work.checked _ 0x74e8b72a6e5439c5ce2365b1b469ce2d9b139723586cd8d8d39c5ad35a1ce2e711ac1738e70d9b0cd69ad1b361b2d9b0639c7386cd86c6b4d68d9b0d9b16d360e09ad69b0db2d8d683a790bb196d9c3631d8b3b17386b468436a747953b321ce2e9c1b36368d39c5ad3686cb9c46d835b1c674e8da70d974e8382e6731b39866b4da3670d9c5b360c6cd366c33666c6d38d9844d5b2d935a346ad96c6b4685b63339c5cd86cb9c1b0e95d38e70d97383820
  decide +kernel

theorem part_llrlrrrllrllrrrr : start.l.l.r.l.r.r.r.l.l.r.l.l.r.r.r.r.ok :=
  Work.join start.l.l.r.l.r.r.r.l.l.r.l.l.r.r.r.r (by decide +kernel) part_llrlrrrllrllrrrrl part_llrlrrrllrllrrrrr

theorem part_llrlrrrllrllrrr : start.l.l.r.l.r.r.r.l.l.r.l.l.r.r.r.ok :=
  Work.join start.l.l.r.l.r.r.r.l.l.r.l.l.r.r.r (by decide +kernel) part_llrlrrrllrllrrrl part_llrlrrrllrllrrrr

theorem part_llrlrrrllrllrr : start.l.l.r.l.r.r.r.l.l.r.l.l.r.r.ok :=
  Work.join start.l.l.r.l.r.r.r.l.l.r.l.l.r.r (by decide +kernel) part_llrlrrrllrllrrl part_llrlrrrllrllrrr

theorem part_llrlrrrllrllr : start.l.l.r.l.r.r.r.l.l.r.l.l.r.ok :=
  Work.join start.l.l.r.l.r.r.r.l.l.r.l.l.r (by decide +kernel) part_llrlrrrllrllrl part_llrlrrrllrllrr

theorem part_llrlrrrllrll : start.l.l.r.l.r.r.r.l.l.r.l.l.ok :=
  Work.join start.l.l.r.l.r.r.r.l.l.r.l.l (by decide +kernel) part_llrlrrrllrlll part_llrlrrrllrllr

theorem part_llrlrrrllrlrlll : start.l.l.r.l.r.r.r.l.l.r.l.r.l.l.l.ok := by
  apply Work.checked _ 0x6cd8e6c2b5366c6cd856a35a6c6cd5a856a6b4d8d9ab50ad43b1c56e29b638ade146ce70d9b0adb14d9ce1b3615b98a0
  decide +kernel

theorem part_llrlrrrllrlrllrlll : start.l.l.r.l.r.r.r.l.l.r.l.r.l.l.r.l.l.l.ok := by
  apply Work.checked _ 0x6b59ac6366cc33665ad35a349ab66c435b3631ad45b66636a30e99d31b2e61b386cd8b5a6d0d9b16cd88d9b306b4d5a363665d31ce2da706d074cd3a71d30db0d69b474c6b4d68d69d06d0d5b3466ccda668c1b34d5b0d9c6ce1ad3670636732e98d96c8366c6b4d686cd8da6b40e674c6cb61b4e1ad35a35a6d0d9c5ad368366cd81ad3568e6369c74c738b69c1b601b4da0
  decide +kernel

theorem part_llrlrrrllrlrllrllr : start.l.l.r.l.r.r.r.l.l.r.l.r.l.l.r.l.l.r.ok := by
  apply Work.checked _ 0x1b33399b1b361b30d96cd8d9b0d0d999cce6366c36c61b2d9b1b361cc0d5ab635a346b59ac61ad9b1b18d6d363036794e86b60da7474e874e8e9c1cda6c39cc366c3a9c74e86e6360d9c1b34d9b0d69ad1cb4da1b8d8b5a6d01d334e99cc35a72d1ad3a1b362d69b40d6a74cd35a747301b36366c2e669ccd1b8e70d9b06d38366c6cd86cd8d9b0d6c6ce0e4399cc6cd86cd8b5a72d0d9b16cd886b358d69b46d386ce2da79006cd8d6c34d9b1b2d84d9b1ad866cd8d96c30e71ad61b3619b38d9c2738d5a3673833669acd843665ae4da31ad38cd96c9ae461b36370cd9c6ce1366c6d869b36366c206cd98d9cc0
  decide +kernel

theorem part_llrlrrrllrlrllrll : start.l.l.r.l.r.r.r.l.l.r.l.r.l.l.r.l.l.ok :=
  Work.join start.l.l.r.l.r.r.r.l.l.r.l.r.l.l.r.l.l (by decide +kernel) part_llrlrrrllrlrllrlll part_llrlrrrllrlrllrllr

theorem part_llrlrrrllrlrllrlrl : start.l.l.r.l.r.r.r.l.l.r.l.r.l.l.r.l.r.l.ok := by
  apply Work.checked _ 0x1b2d66b18d6d235b3631b364365b362c6b5a61ad9ac635b20d6c743669b2d86ce3670d69b38391b365b1b2d906cd6369d1b4e1b38b69d03ad36681b34d9b0b59b346cd8da1c8d6b1ccd8e66c2359ab46ce39c359ce0d1ce669b2d80732d9b1365b388d9c5ad8db0c6ccb66c4365cc9ad91b2d9c6356cc81b3a70d6c0
  decide +kernel

theorem part_llrlrrrllrlrllrlrr : start.l.l.r.l.r.r.r.l.l.r.l.r.l.l.r.l.r.r.ok := by
  apply Work.checked _ 0x1acd635731ab64366cb6365a8359b361b366c0d69ccd8d9b06d69b341ad98d730365b3626cd66cc46b366359b3606cd96c6b436b358369ad80d9d386b60d9c7386ce39c1b31d334e9c72366c6cd86e39b036731b41ccd3a66c366c6ce1cb6366c1b4e074ce63a71cc36d1b86da37073370d9b06b6368356b1ad3a36d27436716d3a01b398d6393a669ccd86e370d9b06b6360d9a6cd866ad98d9b1b360da70366c6cd85acd9a366c6cd8369c1acd98d9b1b386ce39c1c81b2d8d68cd96c6cb64635b1ad19b2d8d5b230d9b1b361a6ce369b4366e0d86cd8d9b0ce71b4da1b39c1c0d995b3629b34b366c586b8d8b96c6b4635b1b466cb635c8c074e35a9b50d9d380
  decide +kernel

theorem part_llrlrrrllrlrllrlr : start.l.l.r.l.r.r.r.l.l.r.l.r.l.l.r.l.r.ok :=
  Work.join start.l.l.r.l.r.r.r.l.l.r.l.r.l.l.r.l.r (by decide +kernel) part_llrlrrrllrlrllrlrl part_llrlrrrllrlrllrlrr

theorem part_llrlrrrllrlrllrl : start.l.l.r.l.r.r.r.l.l.r.l.r.l.l.r.l.ok :=
  Work.join start.l.l.r.l.r.r.r.l.l.r.l.r.l.l.r.l (by decide +kernel) part_llrlrrrllrlrllrll part_llrlrrrllrlrllrlr

theorem part_llrlrrrllrlrllrrll : start.l.l.r.l.r.r.r.l.l.r.l.r.l.l.r.r.l.l.ok := by
  apply Work.checked _ 0x6cd8d6c2d5a6ad44d9c5b34d6c23666cd85b4d626b35a35ac4366c5ad35a349b2d9b11b3635a2d5a6ad44d996cd35cc20d66d33466ad3665cc31b4b5ac45ad62b56cd14d9b174a1d334e65d30db0d9c5b4c6cd8b6711b0d66cd19ab4d996a30b59d33467334d99730c6b3568d6b110
  decide +kernel

theorem part_llrlrrrllrlrllrrlrl : start.l.l.r.l.r.r.r.l.l.r.l.r.l.l.r.r.l.r.l.ok := by
  apply Work.checked _ 0x6b4d68d69d0d9b16b4d68366cc366c5ad35a1b4d8b66c46d835a71cc6cd8b6986d1ad363698d9b16b4da0e0d69c731ad368da706c6b368d9c359ad1acda0e1acda668cd99a6b4e39860d69ad1cb4da1b362d969b41ae4d8d9b0db49c6e33661b9360c74cd3a674c366c5ad386cd8b66c41b2d9356c8d66b4365a6ad91b35a06b4d68d69d0d69ad1ad35a0d9b30d69ad1ad35a1b362d69ad06cd8369c726b4da36986d1ad368da6366c5ad3683603a70
  decide +kernel

theorem part_llrlrrrllrlrllrrlrr : start.l.l.r.l.r.r.r.l.l.r.l.r.l.l.r.r.l.r.r.ok := by
  apply Work.checked _ 0x6cd8d9b0e62d69d1b4e1ad3a35a741b361356a6b45d334e99d30d88e65a9b339916d334d69d1d30d89ce366357382d5a732d4435a6b469b4e8e9d0e65d3835b1b41ad3399cc6cb61b381a6cd8d68e62da746e4c6d3a369d06cd984d6a6b45d334e99d30da20
  decide +kernel

theorem part_llrlrrrllrlrllrrlr : start.l.l.r.l.r.r.r.l.l.r.l.r.l.l.r.r.l.r.ok :=
  Work.join start.l.l.r.l.r.r.r.l.l.r.l.r.l.l.r.r.l.r (by decide +kernel) part_llrlrrrllrlrllrrlrl part_llrlrrrllrlrllrrlrr

theorem part_llrlrrrllrlrllrrl : start.l.l.r.l.r.r.r.l.l.r.l.r.l.l.r.r.l.ok :=
  Work.join start.l.l.r.l.r.r.r.l.l.r.l.r.l.l.r.r.l (by decide +kernel) part_llrlrrrllrlrllrrll part_llrlrrrllrlrllrrlr

theorem part_llrlrrrllrlrllrrrl : start.l.l.r.l.r.r.r.l.l.r.l.r.l.l.r.r.r.l.ok := by
  apply Work.checked _ 0x6cb5a6cd18d9b1b48d9b1ad35a31b366c0d96b4d5a31ad6c46b5a6b46366c83674c6d839974c732e646e1b362d99366c5b362386cd365b0cd969ccb591874cd369c74c38da66c6b4da35a70635ad19acd99a21cce6365b2366c6cd86b6366c18d6c732e98e65cc8366b1b3586cd6366b03a71d31ccba61b386cd8b5a6d0d9b16cd88d6c1b34d5b0d8da71cc6ce2da70701d3a0
  decide +kernel

theorem part_llrlrrrllrlrllrrrrl : start.l.l.r.l.r.r.r.l.l.r.l.r.l.l.r.r.r.r.l.ok := by
  apply Work.checked _ 0x1ad368d69d0d9b16b4da0dc66b46cd86da4e366c3719b341ce0d9a74cd86cd8b5a70d9b16cd88372669b4e8f261ad35a3969b4369b16b4d681b53a669ad38e980d9b1b386cd8d9b06d386d938f135a746d938366c6d361b36369b035cc6b6074ce98e65d30da6c6cd874cd8da6c1b381ad3a36d27435a6d1b4e83674c734734d86db138d6c6b60d9b5386d81b360d9a73361ad35a35a70db1b16cb4da00d9b1b2d866cd626cd8d5b0cd9b11ad3568e71b360cd9b1359ad1b366866cd886b635a335b1ad918d6c6b466b635a30d9ce1b3619b358d9ac31b36366c3366c6cd86035acc6b660
  decide +kernel

theorem part_llrlrrrllrlrllrrrrr : start.l.l.r.l.r.r.r.l.l.r.l.r.l.l.r.r.r.r.r.ok := by
  apply Work.checked _ 0x1b36366c34da6d1b4e86ce2da741b360d9b19cce6399cc360d9a6cd1a6ce3670d9d1b38369b06cd8ce6731cce61cc0d9a6ad1b38b993597321b366c6cb606ccd9b0d9b3606cd35a3369c74e1b4e3a706ce0d6c66cd8d9b0d80e66e64e86ce60
  decide +kernel

theorem part_llrlrrrllrlrllrrrr : start.l.l.r.l.r.r.r.l.l.r.l.r.l.l.r.r.r.r.ok :=
  Work.join start.l.l.r.l.r.r.r.l.l.r.l.r.l.l.r.r.r.r (by decide +kernel) part_llrlrrrllrlrllrrrrl part_llrlrrrllrlrllrrrrr

theorem part_llrlrrrllrlrllrrr : start.l.l.r.l.r.r.r.l.l.r.l.r.l.l.r.r.r.ok :=
  Work.join start.l.l.r.l.r.r.r.l.l.r.l.r.l.l.r.r.r (by decide +kernel) part_llrlrrrllrlrllrrrl part_llrlrrrllrlrllrrrr

theorem part_llrlrrrllrlrllrr : start.l.l.r.l.r.r.r.l.l.r.l.r.l.l.r.r.ok :=
  Work.join start.l.l.r.l.r.r.r.l.l.r.l.r.l.l.r.r (by decide +kernel) part_llrlrrrllrlrllrrl part_llrlrrrllrlrllrrr

theorem part_llrlrrrllrlrllr : start.l.l.r.l.r.r.r.l.l.r.l.r.l.l.r.ok :=
  Work.join start.l.l.r.l.r.r.r.l.l.r.l.r.l.l.r (by decide +kernel) part_llrlrrrllrlrllrl part_llrlrrrllrlrllrr

theorem part_llrlrrrllrlrll : start.l.l.r.l.r.r.r.l.l.r.l.r.l.l.ok :=
  Work.join start.l.l.r.l.r.r.r.l.l.r.l.r.l.l (by decide +kernel) part_llrlrrrllrlrlll part_llrlrrrllrlrllr

theorem part_llrlrrrllrlrlr : start.l.l.r.l.r.r.r.l.l.r.l.r.l.r.ok := by
  apply Work.checked _ 0x1b4d8e70da6c6ce0b65ad35a26b5a46b66c4d6c86ad9b1635b28d6cd89ad904e99cc732d86d368da6c36a6d1b4d823a71d38732e61ad69ad18d7322d6cd8d6c31b369c6135b349b516d9936a21b36366c35aa6d91ad9b137321b4e2da9d40366c7386cd8e705ad69368e70dac71b0db26d1b874e3609ccd8e66c2da9b46d361ad4da369b046cd8d98b6a6d1b4da1b4d8e704d9a6ac6d38e70d9c73820d6a6b51ab94d5ca1ad35a35a9ad40
  decide +kernel

theorem part_llrlrrrllrlrl : start.l.l.r.l.r.r.r.l.l.r.l.r.l.ok :=
  Work.join start.l.l.r.l.r.r.r.l.l.r.l.r.l (by decide +kernel) part_llrlrrrllrlrll part_llrlrrrllrlrlr

theorem part_llrlrrrllrlrrll : start.l.l.r.l.r.r.r.l.l.r.l.r.r.l.l.ok := by
  apply Work.checked _ 0x1ad356a35a9aad50d9ad1b4d682b56a6b3586cd6359ad05356a6ad46ab9c5355ce286b4d5a8d6a6ad5056acd58d59ab0d69ab46ad3656a0a3956a6e32b651b2b4d9b15a86b4d6a3569cab5056b4d68d66b435a6b46b4d6829b638ad9b14db1c56cd8a3671b3856b4a6ccd9b0ad6c50d5ca9aad9c51e32b594db195b36282b569cad1ab4d5a1ab4d95a35a6ad050db1b61cb616d8d6c396c26d35a366b4365cd82d69ad1ad35a1b2d9ad045b36369b4366e0ad6b46b61b635b0535a6b51ad53572a1cda366b415ad355a35a6ad0da6b46b4d5a0a0
  decide +kernel

theorem part_llrlrrrllrlrrlrlll : start.l.l.r.l.r.r.r.l.l.r.l.r.r.l.r.l.l.l.ok := by
  apply Work.checked _ 0x1b32d9b1b361b8c4d9b16cd3668dc630d9b16cd8d9b0d9b1c31b36362d99b361ab58720d6b34d1ad9a686c6ad99a4d5acd20e9d1ce1ce3986b68d7362371ad0db36a1b8da06cd3668d6d89ab46cb4db486b6935c8d69ad01b2dc6396c8da5b49b2d90d99ce8c6cb646cd68cd66ac4dc5b6206b36368d9c70dc6cc6ce0e71b1b361ce370d86b63635b1b036761cc73a3b1c1b8d68d9b06cda6367839c6b1b360d69b46b4da01ccce63ad8da0d66b1b4da3674396ce035c9b1b2d935b21cb64d68d96e31b2d90359b3636371c1acd9b47386ce39c06b4d8d66b0d96c9ad91b2d9365b201ad38d9b1369c6b4d6835a6b46cd89ad4d68d69ad035ca6da6c1b4cd9b1369c6b4da00
  decide +kernel

theorem part_llrlrrrllrlrrlrllr : start.l.l.r.l.r.r.r.l.l.r.l.r.r.l.r.l.l.r.ok := by
  apply Work.checked _ 0x1b3399b1b30dc3a713ca7a472da7135ad4da07339c0dcb4d9c6cc19e89ccd34db1b361ce1b30d9a696cd8d9b0e6c6c358365c9a6cb64c3666738d8d1b341ad4d69b1a356ca9ad35a3950da6b46b4da6680
  decide +kernel

theorem part_llrlrrrllrlrrlrll : start.l.l.r.l.r.r.r.l.l.r.l.r.r.l.r.l.l.ok :=
  Work.join start.l.l.r.l.r.r.r.l.l.r.l.r.r.l.r.l.l (by decide +kernel) part_llrlrrrllrlrrlrlll part_llrlrrrllrlrrlrllr
