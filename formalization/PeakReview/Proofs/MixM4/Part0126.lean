module

public import PeakReview.Proofs.MixM4.Part0125

/-! Mixed root 4, leaves 2472403 through 2492334 of the proposed subdivision.
The unsigned trace checks both children even if an earlier guard could have closed their parent. -/

@[expose] public section

namespace StatePeaks.Proof.Mesh.Fast.M4

set_option maxHeartbeats 40000000
set_option maxRecDepth 32768

theorem part_lrrrrllllrrrl : start.l.r.r.r.r.l.l.l.l.r.r.r.l.ok := by
  apply Work.checked _ 0x76b46f2172d89b39b0eb66365b3603d1c36d86c7a3a359b06cd80ead969ad913a9b7186e867a33b19c9ce39c0db3335c6c366e1a6b635c0365a6d900
  decide +kernel

theorem part_lrrrrllllrrrrl : start.l.r.r.r.r.l.l.l.l.r.r.r.r.l.ok := by
  apply Work.checked _ 0x74e666cdc361b8d8dc635b3661ce39c06dc6635738e9b60dc6074db38c3741ad935b46c6c8d9adc361ad98d6b4399b03a738e70d8da476718da738738e706cd5a8d6cc03a6d8d8e4766e19b203a79a738738d86b4d6a35a7340ead68d69ce0e9c6d8da03d36c3c34e69ce1ce3a6d8079a6e1d35b0dd06b5366c35a738037199ce39c366e0734dc374636cd8734e701b7466366738dc39d180d9d36c1cd8d86d8db0e9b606cd8dc6c3746cc1ae71bc1ac356a733586b4e706cd8da35a6ad40d79361ab5a36c356a6cd439c6b636806b66366b46cda1ce3703b1cd361b636c3a6d80e9cd39c3673835a6b46ce701d8d69cd8734e70736368d69ad000
  decide +kernel

theorem part_lrrrrllllrrrrr : start.l.r.r.r.r.l.l.l.l.r.r.r.r.r.ok := by
  apply Work.checked _ 0x74e9b636c35874d6c39c6e0766c6ce1b36360e9b368d9b0d9c6cd80794f38d83ad1e666d8e01acd3671b30d5b0d69a6cdc36687334e71b039a66d6603b27670dc8dec0dc71c9b935b0e6c6d0dc6d8c0f4738e61d9b0dc6c1d9b1ce1b38e6c0eb68d9b0e71b38039726c6cd8d9b0e5c86d36366c6b8d86b9073668d9cc3a71d8d9b035a6c6d368d98dc6c00
  decide +kernel

theorem part_lrrrrllllrrrr : start.l.r.r.r.r.l.l.l.l.r.r.r.r.ok :=
  Work.join start.l.r.r.r.r.l.l.l.l.r.r.r.r (by decide +kernel) part_lrrrrllllrrrrl part_lrrrrllllrrrrr

theorem part_lrrrrllllrrr : start.l.r.r.r.r.l.l.l.l.r.r.r.ok :=
  Work.join start.l.r.r.r.r.l.l.l.l.r.r.r (by decide +kernel) part_lrrrrllllrrrl part_lrrrrllllrrrr

theorem part_lrrrrllllrr : start.l.r.r.r.r.l.l.l.l.r.r.ok :=
  Work.join start.l.r.r.r.r.l.l.l.l.r.r (by decide +kernel) part_lrrrrllllrrl part_lrrrrllllrrr

theorem part_lrrrrllllr : start.l.r.r.r.r.l.l.l.l.r.ok :=
  Work.join start.l.r.r.r.r.l.l.l.l.r (by decide +kernel) part_lrrrrllllrl part_lrrrrllllrr

theorem part_lrrrrllll : start.l.r.r.r.r.l.l.l.l.ok :=
  Work.join start.l.r.r.r.r.l.l.l.l (by decide +kernel) part_lrrrrlllll part_lrrrrllllr

theorem part_lrrrrlllrl : start.l.r.r.r.r.l.l.l.r.l.ok := by
  apply Work.checked _ 0x1bd38c71e72e46e70735a36e903d63c06cce746d3873876730e6c0d72d8d8f1c07cba42ead661d037199cd5a8db50e706e32d39ad1b617388738e399c4d5a6cb46cb5365ad321b5a36b506cdab6439c0e71c5b29b36366b4369b0b66d873841bc5378a8dce3346e665a80
  decide +kernel

theorem part_lrrrrlllrr : start.l.r.r.r.r.l.l.l.r.r.ok := by
  apply Work.checked _ 0x1f38d9c363d1876c731d381db19b93474d8d8d66cc6c1b8d8d9cc1b4e359ad0e71b360e6c6c0f2d726c35ac3a71cc7668d8f31b0396c9cb64736c39b0d9b3003acd723ce19d9278d9b0ceb34db0680f5367366c39ad83c70cd9e3d0607e65036a6b46da1cc6ce345b536b439c366c7309ad35a36c35a6b47439b1c730b56ad1ab5356c86ad4d6a6b41b4db0d9b046d2cd4e9d1a6b0b96c9c726a6d2da4e96c8d7270e71c846aad995ba33644eaa0
  decide +kernel

theorem part_lrrrrlllr : start.l.r.r.r.r.l.l.l.r.ok :=
  Work.join start.l.r.r.r.r.l.l.l.r (by decide +kernel) part_lrrrrlllrl part_lrrrrlllrr

theorem part_lrrrrlll : start.l.r.r.r.r.l.l.l.ok :=
  Work.join start.l.r.r.r.r.l.l.l (by decide +kernel) part_lrrrrllll part_lrrrrlllr

theorem part_lrrrrllrll : start.l.r.r.r.r.l.l.r.l.l.ok := by
  apply Work.checked _ 0x1b9b3874e46f80fb850f8d9c7609ae371d835c8ec6dc9c9372725e7646ce703c9c839c6e5c9372e481e371d807bc8b7645bb2220eb9c3a29b8e371c2e5c9372a7474ab9c6c5d28da1ce372a6d05b8e371c21eba9c2a0
  decide +kernel

theorem part_lrrrrllrlrl : start.l.r.r.r.r.l.l.r.l.r.l.ok := by
  apply Work.checked _ 0x6d4e3572b46d0e5b4e0b5ce14d99729ce362dc711b61b8d8b69c4da6d61ce17368d88d6b06ae568e8d69b32e51ad605b953a3956e362e51b43a5b5a3823569b32d991ad86cad94dc6c5b36235ac1ad68da366ad46b5816d4da3569b38b51b60e9c6b5a3682736362d6c6d135ad1acd5a86cdb05b635ad0e6c235ad0da6d87385b398d6c26b4d96a35a6cb6436b46cd682d9ab46b356a1b636b046cdb18395a9b8d8b6711ad686ccb664e6c6c5ce362366b40b67174a6cda370b9c6c46d61cd8d8b5a6d136b1b35a1cda16d36b0e708d6b06ad95ca368e5729b8d8b6711ad6043c9572dac70e8bc946ce3670cbb385356b46d86cd5a8d6b072d85b538d6b46d0e5b3820
  decide +kernel

theorem part_lrrrrllrlrrl : start.l.r.r.r.r.l.l.r.l.r.r.l.ok := by
  apply Work.checked _ 0x7b22f644f64ec84be49d8e6c3b361e41eb92797241e5c93cb92366c6cd86ec8d8dc6c39c6cc39726b903e5a4f2c81e2f913d93b210e5cd8763c1e1cb9c366b0f81b2d9b0d96cd8366c6b4d86cd8d69b03d8ec0770bb44f3176cd221d98eb43af261ec0f1f607a3d80d9b1b361b664d9b06cd8db320d99b31b33661ad35a1b5c9b837174d63720ea764753ac0db1b58731ce360dd91b1b8d86cd8d9c0738cd4d9c6cc359a9b33660d9b1d3b07387589b38d8d91e9e0d69d8e839c74ea0ec6d87386cd806cd8d969b0d9a6ad360d9b2d1b356a039c5cf073c3d870764ec8d96cd86cb726c06cb9726c365cb9360e5c9b1ba363670e5c872e4d8dd1b1ba35b072e40ec9d91b2e5a6c365cba4d800
  decide +kernel

theorem part_lrrrrllrlrrrlll : start.l.r.r.r.r.l.l.r.l.r.r.r.l.l.l.ok := by
  apply Work.checked _ 0x763b1b3a9d0d9b06e4e474d57636361cd353cc74d81d4e8d56b6339503ce3c8d9ce01d36cd1ab9c1d38dad1b40ece9d0d9b03d3a3b1d839c6e0d56a74d35b1873353b1d80765d8e1d363b1d81d53a355d335801cb939722d9b31ba8d8dc6c1cb9390d9b1b8d86e8d9b072e4e46cf272f1c0d5ad1b61ab53566a874e35b1b40d9b1b8d86ea36600
  decide +kernel

theorem part_lrrrrllrlrrrllrll : start.l.r.r.r.r.l.l.r.l.r.r.r.l.l.r.l.l.ok := by
  apply Work.checked _ 0x7a4e5e3839e439c6d8e1cce70371c6e386e3b03d1c6c6cc7938ecd876703b1d1e8eb601ab5366c672b0d5a9ad34d9a60d9b1b61ab4d5a81cbe1c39c68f272ece1c0d6b46d86ad4e566a874e8d6c740371b1b1ae70e781cd8e35a6b50d9c7306cd39b90db46b5a1cd87339c06b9e1b1b30d9a9cd39a1cd8e9d06ad4d59a8d5b3036674e3d875c0f1c6c1ab53666ac356a734e60d9b46d1b35a36c00
  decide +kernel

theorem part_lrrrrllrlrrrllrlr : start.l.r.r.r.r.l.l.r.l.r.r.r.l.l.r.l.r.ok := by
  apply Work.checked _ 0x1d6356a7339873639c1aad5a8d5a9b3503b1b55a8d573350e9c6da3a03a74e8ec760e71d36c0d99aa74d8ec687398ec7601d8e69acc763a6c1d3a3b1d81ab535b1a72b0d56a9d34e9a00e9ce39c3673a0d69cd1b4e701d8d6a738738e706ad5a8d5a734079d871a738e70e71cdb00e9ce3a6b60e9b61c35a9ce1cd39c00
  decide +kernel

theorem part_lrrrrllrlrrrllrl : start.l.r.r.r.r.l.l.r.l.r.r.r.l.l.r.l.ok :=
  Work.join start.l.r.r.r.r.l.l.r.l.r.r.r.l.l.r.l (by decide +kernel) part_lrrrrllrlrrrllrll part_lrrrrllrlrrrllrlr

theorem part_lrrrrllrlrrrllrr : start.l.r.r.r.r.l.l.r.l.r.r.r.l.l.r.r.ok := by
  apply Work.checked _ 0x1d8
  decide +kernel

theorem part_lrrrrllrlrrrllr : start.l.r.r.r.r.l.l.r.l.r.r.r.l.l.r.ok :=
  Work.join start.l.r.r.r.r.l.l.r.l.r.r.r.l.l.r (by decide +kernel) part_lrrrrllrlrrrllrl part_lrrrrllrlrrrllrr

theorem part_lrrrrllrlrrrll : start.l.r.r.r.r.l.l.r.l.r.r.r.l.l.ok :=
  Work.join start.l.r.r.r.r.l.l.r.l.r.r.r.l.l (by decide +kernel) part_lrrrrllrlrrrlll part_lrrrrllrlrrrllr

theorem part_lrrrrllrlrrrlr : start.l.r.r.r.r.l.l.r.l.r.r.r.l.r.ok := by
  apply Work.checked _ 0x1ae7878e1e330d9c6ce1b3a1b31ad8e9c6ad5a86ce7035c6e386e381d8d9b0e9c6e0d71b386ce0ec6b4da366c3671b381d8e9c6b5a1ce39c01b363671b386c366c6ce3670d83666cc6b4734d8d6371c6ce06d368e71a738d1b38dc70035b61adc4e9ad81b6c4d6b46d878dc71b3836b40e9d91ad6365ad3600
  decide +kernel

theorem part_lrrrrllrlrrrl : start.l.r.r.r.r.l.l.r.l.r.r.r.l.ok :=
  Work.join start.l.r.r.r.r.l.l.r.l.r.r.r.l (by decide +kernel) part_lrrrrllrlrrrll part_lrrrrllrlrrrlr

theorem part_lrrrrllrlrrrr : start.l.r.r.r.r.l.l.r.l.r.r.r.r.ok := by
  apply Work.checked _ 0x1acdc6b720db26d91b362d9c6ce1b3b06cc1ce36c9b640d96e26cb710d72cf146cd8d9d4e86cd83972e43679c397b0e06ab66c726cb0d9c66a6b6366366c720f2ad46ab66c672a06cdc3aa7966a1b39c03679361b55a8d56ccd50e9c6d8e06b636753a1b3606bc59a35b1a6ce31d366c3b1b3074d3b1a3b361d9c06ab5366c69b3630d9a66a9ad8d366c680ec6ab66c69cb0d719a9d36635b1a0f2a9aad9b19ca8035a6b45cf923639c74e86b60e5cb906e38dc70d9c6ce0d69ad0e5d9c387938f61d701e4f17670e06b5a36c356a72b3543a746d8e81cf23639c74e86cd801da36bb126b9392ec73cb2367381bb10764ec8dcb9361b9726c00
  decide +kernel

theorem part_lrrrrllrlrrr : start.l.r.r.r.r.l.l.r.l.r.r.r.ok :=
  Work.join start.l.r.r.r.r.l.l.r.l.r.r.r (by decide +kernel) part_lrrrrllrlrrrl part_lrrrrllrlrrrr

theorem part_lrrrrllrlrr : start.l.r.r.r.r.l.l.r.l.r.r.ok :=
  Work.join start.l.r.r.r.r.l.l.r.l.r.r (by decide +kernel) part_lrrrrllrlrrl part_lrrrrllrlrrr

theorem part_lrrrrllrlr : start.l.r.r.r.r.l.l.r.l.r.ok :=
  Work.join start.l.r.r.r.r.l.l.r.l.r (by decide +kernel) part_lrrrrllrlrl part_lrrrrllrlrr

theorem part_lrrrrllrl : start.l.r.r.r.r.l.l.r.l.ok :=
  Work.join start.l.r.r.r.r.l.l.r.l (by decide +kernel) part_lrrrrllrll part_lrrrrllrlr

theorem part_lrrrrllrr : start.l.r.r.r.r.l.l.r.r.ok := by
  apply Work.checked _ 0x1af62f3848de71e38d68796e40f23ce26cb66c365b360da6c6b8d9c35a1acd9c6836c9b646cb5a6c365b3601cd9b64da1e7003be4bb64db2120f9c2a7356a3b0db1c2e5c935ad1b1ad35a36c1b38db1c16da8f0db1e087d98a835ee5c88f1f485f087ca7950e7275a4ea45e2f240
  decide +kernel

theorem part_lrrrrllr : start.l.r.r.r.r.l.l.r.ok :=
  Work.join start.l.r.r.r.r.l.l.r (by decide +kernel) part_lrrrrllrl part_lrrrrllrr

theorem part_lrrrrll : start.l.r.r.r.r.l.l.ok :=
  Work.join start.l.r.r.r.r.l.l (by decide +kernel) part_lrrrrlll part_lrrrrllr

theorem part_lrrrrlrlllllllll : start.l.r.r.r.r.l.r.l.l.l.l.l.l.l.l.l.ok := by
  apply Work.checked _ 0x6d8d8
  decide +kernel

theorem part_lrrrrlrllllllllrl : start.l.r.r.r.r.l.r.l.l.l.l.l.l.l.l.r.l.ok := by
  apply Work.checked _ 0x1cccd726b91b38371b46c6d368e5b239c6b40d66ce2d46cb4e71b85ce20
  decide +kernel

theorem part_lrrrrlrllllllllrrl : start.l.r.r.r.r.l.r.l.l.l.l.l.l.l.l.r.r.l.ok := by
  apply Work.checked _ 0x1ab5728d8d99729b6711b43671ad68d83939b951b8736370723715b38a74d36c5872cdb14d9cb06ad4d9b16a8d572a76335c581b3872ad9728da35b1729b5b11ad98369b46ab5728da0d98396b626e46d86e4e35b06ae535a8da396b89b91b606d8d872adb17388e969ba4372b46ccb4d65b388369b586cda0db1b06cb94d99b30d5b26b6366c0e59b8a793961ae53666cc0d9b1b83a5ad89ba46b6686cd8ce9639b19b358c1b38b671396cd88d6b0e96b626e91ae6681b363700
  decide +kernel

theorem part_lrrrrlrllllllllrrr : start.l.r.r.r.r.l.r.l.l.l.l.l.l.l.l.r.r.r.ok := by
  apply Work.checked _ 0x1b93635b30d96cd89cb710d7169b5b11b46b6c4dc8db0366c6e0d6c6cd8795355d2d06d35b0e9b41cd8dc0d96d89b36366c1ad8d9b0e9ad81ae94d9728d96cd89b2d906cd6b0db06ce94d99a3719b3626cd8dc60db1729bb11ad986bb139a35b30366d1b60366c6c9b6366c1cd6c3d06cba5365b6235b26d8d906cd68e569b32d990d9b606cd8ce963719b3630e66cd8c6b636c60e969ba46b661ba4eb60d9b360366b46b4d686cdb01b6366c39b60f46365b3626cd8d986b6366c3a6b60366b472b94d5ca1b37036c66cd8c6ce6399ad06b98d9ad83a6e6074b3b16366c66cd630d9b19b358c7335c366c606b5a395ca72b50d9b600
  decide +kernel

theorem part_lrrrrlrllllllllrr : start.l.r.r.r.r.l.r.l.l.l.l.l.l.l.l.r.r.ok :=
  Work.join start.l.r.r.r.r.l.r.l.l.l.l.l.l.l.l.r.r (by decide +kernel) part_lrrrrlrllllllllrrl part_lrrrrlrllllllllrrr

theorem part_lrrrrlrllllllllr : start.l.r.r.r.r.l.r.l.l.l.l.l.l.l.l.r.ok :=
  Work.join start.l.r.r.r.r.l.r.l.l.l.l.l.l.l.l.r (by decide +kernel) part_lrrrrlrllllllllrl part_lrrrrlrllllllllrr

theorem part_lrrrrlrllllllll : start.l.r.r.r.r.l.r.l.l.l.l.l.l.l.l.ok :=
  Work.join start.l.r.r.r.r.l.r.l.l.l.l.l.l.l.l (by decide +kernel) part_lrrrrlrlllllllll part_lrrrrlrllllllllr

theorem part_lrrrrlrlllllllrl : start.l.r.r.r.r.l.r.l.l.l.l.l.l.l.r.l.ok := by
  apply Work.checked _ 0x1b638
  decide +kernel

theorem part_lrrrrlrlllllllrrl : start.l.r.r.r.r.l.r.l.l.l.l.l.l.l.r.r.l.ok := by
  apply Work.checked _ 0x6e4d8da35a6b4366d1c6d36360d98d5b29cb646c6e4da3686cd68e35a9ad4706ce0d69b36346d34d9b606d4e730d69cd06ce1aba535ca365a6ad90d572a733651cad94d728371b03666b4d68d9b0369b346e361ad35a369b41cd8d86b4d6c8d69b3435a9b91b1b36368366c6c1cda36c398d69b4d9b06cd36c0db1b0d6c9ad8d91b35b0e6d81ae53568d6c9ad906cd8d81ccd8d726b46b4d680
  decide +kernel

theorem part_lrrrrlrlllllllrrr : start.l.r.r.r.r.l.r.l.l.l.l.l.l.l.r.r.r.ok := by
  apply Work.checked _ 0x6cd6c39b43718d69ad1ad366d0366c6e0d96c9ad91b6364d9ad81ba4d8db0d5a6b641b3636c0e6c786c6b6366c366cd8366d1b81b36361b36364d6c6cd8369b361cdb0365ca6cd8d91ad9366c6cd80d9b1b80dc6c7386d8db0e5c8e6c6b9035a6d3466cb5356b486b4d68b69b3446c6b64db1b360d9ad87368365ca6ad91ad935a8366e1b60d86d2d4d96cd88d96b626b6435a6d366c16cb5365ad8838d95b3629b362d946cd8b6535b16cd886cb9b1365b2335b26b636461c0
  decide +kernel

theorem part_lrrrrlrlllllllrr : start.l.r.r.r.r.l.r.l.l.l.l.l.l.l.r.r.ok :=
  Work.join start.l.r.r.r.r.l.r.l.l.l.l.l.l.l.r.r (by decide +kernel) part_lrrrrlrlllllllrrl part_lrrrrlrlllllllrrr

theorem part_lrrrrlrlllllllr : start.l.r.r.r.r.l.r.l.l.l.l.l.l.l.r.ok :=
  Work.join start.l.r.r.r.r.l.r.l.l.l.l.l.l.l.r (by decide +kernel) part_lrrrrlrlllllllrl part_lrrrrlrlllllllrr

theorem part_lrrrrlrlllllll : start.l.r.r.r.r.l.r.l.l.l.l.l.l.l.ok :=
  Work.join start.l.r.r.r.r.l.r.l.l.l.l.l.l.l (by decide +kernel) part_lrrrrlrllllllll part_lrrrrlrlllllllr

theorem part_lrrrrlrllllllrl : start.l.r.r.r.r.l.r.l.l.l.l.l.l.r.l.ok := by
  apply Work.checked _ 0x6da370db46e0d9c39727235b1b61b3635b30753a356d1b41b8e1b68dc36d1b8367035b1b386d35b06d8db0d9b41b36361cda370e6d1b839b1b81ba4ec35b0d6c9b4e4369b1b586cf0d6c0d9b1b60d6c6e361b4d6c1ad6366ce0da6b581b36c36c0399cc66cc6cda6c367383397261cdc370e71b0e4e71ce1c8d6d46d1b53636c1b38dc6c1b273572d0dc39b46e0d980d6732d1ab4dc6c5cc86ad5a359ccb40db1b0
  decide +kernel

theorem part_lrrrrlrllllllrr : start.l.r.r.r.r.l.r.l.l.l.l.l.l.r.r.ok := by
  apply Work.checked _ 0x1b936363671b0e6d1c6cd8e0d9c3572d1b361d35b41cd8e706e3835a6b46d39b06b535a35a6b41b6361b93636c3569ad90d5a6d646c6d93636836c6c0d9b1cc6e38d9b06cd8d86ce398da6c6ce0d9b1b360d9b1b81b8e34da6d1b360d9b1b835b26d347368dc1b936368d69ad06cdc36c03666cc6cd866d8d8d9b0c6b4d6a35a9ad0d9b1b360d36c71b4da8e1ce3670721b38d98e67234dc7361b361ce361a369b46cd86cda366c1b26d4d8d8d9c6c371c6d8e0d980d9b38d86ccd9b1b381acd5a359b2d40dc70
  decide +kernel

theorem part_lrrrrlrllllllr : start.l.r.r.r.r.l.r.l.l.l.l.l.l.r.ok :=
  Work.join start.l.r.r.r.r.l.r.l.l.l.l.l.l.r (by decide +kernel) part_lrrrrlrllllllrl part_lrrrrlrllllllrr

theorem part_lrrrrlrllllll : start.l.r.r.r.r.l.r.l.l.l.l.l.l.ok :=
  Work.join start.l.r.r.r.r.l.r.l.l.l.l.l.l (by decide +kernel) part_lrrrrlrlllllll part_lrrrrlrllllllr

theorem part_lrrrrlrlllllrll : start.l.r.r.r.r.l.r.l.l.l.l.l.r.l.l.ok := by
  apply Work.checked _ 0x1b3a9c3b0cd98d56e2d46cad4e672875355b38b50726cea70ec30d5cb46d1b8b4de23687538d5b2d1b41b386ea38dc70e61caf14d728d74a6cb710e656a7633714762b5c53c9d28371c356d1b472d37236c1d4e39572e51b41b380d5ba8dc2d1b3a70d9b0ce5c9355b362d472ad535b1732875356b419b3a9d0d9ce0c0d6cc6b69c61b58d5ab40e4
  decide +kernel

theorem part_lrrrrlrlllllrlrl : start.l.r.r.r.r.l.r.l.l.l.l.l.r.l.r.l.ok := by
  apply Work.checked _ 0x72
  decide +kernel

theorem part_lrrrrlrlllllrlrrl : start.l.r.r.r.r.l.r.l.l.l.l.l.r.l.r.r.l.ok := by
  apply Work.checked _ 0x1b38db1c366cc2d9cc6b61365a6ce2d991acb53696b621acd68d6732d066b568d5a72ad50e9ad830d738c369ad1c6b536a361b38dc7069ad8e35a6ad470e66ce0d1cb54e74c35ca734365a6b8b6646cb54e5b48393956a9b6336651b2b6714e576286b35a356a6cd8b950721b369b46c0
  decide +kernel

theorem part_lrrrrlrlllllrlrrr : start.l.r.r.r.r.l.r.l.l.l.l.l.r.l.r.r.r.ok := by
  apply Work.checked _ 0x1acae54e99b8a395b8a6b9435a732d46ab5365aa0e4d5ad1c732d39732368738d5ad1c1c8e74c7386ad366c6cd81b62d9c4e5b62399d31ce606cc6cad539d30e574a7934356a6cd8b9c46ccae54e99ad8c0d98359ad35a39835ca6b46b64db1a1cad539ca35ca6b41b8d874b5c4dc8da35d29b2d0d5a6b946c6cb67136d88da0dc706b6366c369ad839b61b839a6cd8d9b06cd8d4db1b36039b1b0d9729b2d91b36364d6c6cd81cad6c53c9ca35ca6cb641b63606ce3369b472e46e3680
  decide +kernel

theorem part_lrrrrlrlllllrlrr : start.l.r.r.r.r.l.r.l.l.l.l.l.r.l.r.r.ok :=
  Work.join start.l.r.r.r.r.l.r.l.l.l.l.l.r.l.r.r (by decide +kernel) part_lrrrrlrlllllrlrrl part_lrrrrlrlllllrlrrr

theorem part_lrrrrlrlllllrlr : start.l.r.r.r.r.l.r.l.l.l.l.l.r.l.r.ok :=
  Work.join start.l.r.r.r.r.l.r.l.l.l.l.l.r.l.r (by decide +kernel) part_lrrrrlrlllllrlrl part_lrrrrlrlllllrlrr

theorem part_lrrrrlrlllllrl : start.l.r.r.r.r.l.r.l.l.l.l.l.r.l.ok :=
  Work.join start.l.r.r.r.r.l.r.l.l.l.l.l.r.l (by decide +kernel) part_lrrrrlrlllllrll part_lrrrrlrlllllrlr

theorem part_lrrrrlrlllllrr : start.l.r.r.r.r.l.r.l.l.l.l.l.r.r.ok := by
  apply Work.checked _ 0x1b39c3b0cd9369c6ada8d8738d9c19b39c3b0c36a71aada8e1ccdc70726ea36371b0e46b5372368d729ad0d9b1c6b4da360d936b46c6cb4dae236874e356b4706cc0d56ce63b0b46ce635a2e5c93671b386ce616ce70d9b0835b1ad986b635ad03936a72e4d2d9d3a1d8726cc1cd95d8a86d4d6b0e6b541c8
  decide +kernel

theorem part_lrrrrlrlllllr : start.l.r.r.r.r.l.r.l.l.l.l.l.r.ok :=
  Work.join start.l.r.r.r.r.l.r.l.l.l.l.l.r (by decide +kernel) part_lrrrrlrlllllrl part_lrrrrlrlllllrr

theorem part_lrrrrlrlllll : start.l.r.r.r.r.l.r.l.l.l.l.l.ok :=
  Work.join start.l.r.r.r.r.l.r.l.l.l.l.l (by decide +kernel) part_lrrrrlrllllll part_lrrrrlrlllllr

theorem part_lrrrrlrllllrllll : start.l.r.r.r.r.l.r.l.l.l.l.r.l.l.l.l.ok := by
  apply Work.checked _ 0x1b3670d9b0
  decide +kernel

theorem part_lrrrrlrllllrlllrll : start.l.r.r.r.r.l.r.l.l.l.l.r.l.l.l.r.l.l.ok := by
  apply Work.checked _ 0x1ad8d9b0e9b60f46365b3626cd8d9b06b6366e0e9ad80d9b472b94e5ca1b3703719b3631b3639b186b6399ad83a6b981b358ce96366c66cd630d9b19b3631ccd6c366c606d395a6b4366d80db16cd89b61b36c4e1b362dc7384e5b3623696ce709b641b39b0b66b13696d88d9ac5b36272d90d69ad1b35a31b39c369ac19b36366c359ad0d6c6cd983036c6b61cb6c1ce35c1acd68d9b0d5ad16b35a0da6d1b2d680
  decide +kernel

theorem part_lrrrrlrllllrlllrlr : start.l.r.r.r.r.l.r.l.l.l.l.r.l.l.l.r.l.r.ok := by
  apply Work.checked _ 0x1ad8e4e6d83746365cd89cb646cd8d936c6cd80d9ad395a86cd8365b389ad91b371369ad81b3635b30e6c669cce6c606cd66b4366c0d99b6366c39b60dd186cd8da71ca7360d9b3606cd8d936c6cd836c6b61ba0d9729b363646cce6c4d9b1b360366b1b60396c9ae46d3a1ad68b59cb44dac5ad9688e5b272e40
  decide +kernel

theorem part_lrrrrlrllllrlllrl : start.l.r.r.r.r.l.r.l.l.l.l.r.l.l.l.r.l.ok :=
  Work.join start.l.r.r.r.r.l.r.l.l.l.l.r.l.l.l.r.l (by decide +kernel) part_lrrrrlrllllrlllrll part_lrrrrlrllllrlllrlr

theorem part_lrrrrlrllllrlllrr : start.l.r.r.r.r.l.r.l.l.l.l.r.l.l.l.r.r.ok := by
  apply Work.checked _ 0x6cd8b65366c5b362366e16cda26cd8b67384365b89b3636471b2e71366c6cd8360e71ce0e5b26b6366c1b6366c3741b8b94d96e2365cd89b363641b359a8d9b06e0d9b16cd89cb691b62d6c4d686cd8b65366c5b3708e673616d3626d2db106d1b362e5365b6236c5a9ae4365b89b363919b362da536c5b3620e0e66cd85b63589b62d9ac46b58b59b61366b581b8da2d9b14e673616d8d623666b616b635a26d8b66cd841ad86d8ad6c535b16cd88d9b616d29b62d6c4366c65b3629b358b6c51b362b66c5366d85b3620dc1b35ac3636c6c35ac5b3626b6472d6c4dc0cda5b626b46cdb0d86cd8b65365b6236c5ad89ad9060
  decide +kernel

theorem part_lrrrrlrllllrlllr : start.l.r.r.r.r.l.r.l.l.l.l.r.l.l.l.r.ok :=
  Work.join start.l.r.r.r.r.l.r.l.l.l.l.r.l.l.l.r (by decide +kernel) part_lrrrrlrllllrlllrl part_lrrrrlrllllrlllrr

theorem part_lrrrrlrllllrlll : start.l.r.r.r.r.l.r.l.l.l.l.r.l.l.l.ok :=
  Work.join start.l.r.r.r.r.l.r.l.l.l.l.r.l.l.l (by decide +kernel) part_lrrrrlrllllrllll part_lrrrrlrllllrlllr

theorem part_lrrrrlrllllrllrl : start.l.r.r.r.r.l.r.l.l.l.l.r.l.l.r.l.ok := by
  apply Work.checked _ 0x6ce98d9b0
  decide +kernel

theorem part_lrrrrlrllllrllrrl : start.l.r.r.r.r.l.r.l.l.l.l.r.l.l.r.r.l.ok := by
  apply Work.checked _ 0x6cd8b6535b16cd88d6c5b3626cb66c435b26cd8d919ad4da6cd830d8d9b1b26cd8d9b06d366c39b606cb94d96e2356c9b363641b370db0730d6c5b3626cb66c46cb66c4d6d21b362d94db16cd88db16cd89b2d9b1071b362e714d9cc5b8d88d9b16d8d626b62d99b610d96cd89ccd8e7119b362d9b14d9cc5b63620e0d96cd89b2d6c46b6935c86d2d4d96cd88d96b626b641c6cd8b66c5366c5b636235b16ca6d2e66c43657329b362d946ad94d6c5b3620e1ada4d8d98d96cd89ada46b69368335b16cd89cb6b11cb6c4dc1b362da535b16cd88d6c5b3626b69060
  decide +kernel

theorem part_lrrrrlrllllrllrrr : start.l.r.r.r.r.l.r.l.l.l.l.r.l.l.r.r.r.ok := by
  apply Work.checked _ 0x6d2d9b1365ad88d96b62736835b16cd89b2d9b11b2d9b1356b620d8d9b16ca6cd8b66c46ce62e66c4db16b9886cad94d9b16cd88d9b1738a6cd8b66c41b0da5ad626b91ae4d86d2d9b135b48b696d29ae41b62d6c4d722da5b3589ae4366c5b8d89b62d9ce116b62e66c4d6d888396b589ad1b4d86cb5b139b60b96d26b41b62d9b61366b582da5b35689ad90d9b16d8d626d8b99b6116d2d99b61366b5821b3636635c9b1b360d726d1b4d872db1370b5b26d00
  decide +kernel

theorem part_lrrrrlrllllrllrr : start.l.r.r.r.r.l.r.l.l.l.l.r.l.l.r.r.ok :=
  Work.join start.l.r.r.r.r.l.r.l.l.l.l.r.l.l.r.r (by decide +kernel) part_lrrrrlrllllrllrrl part_lrrrrlrllllrllrrr

theorem part_lrrrrlrllllrllr : start.l.r.r.r.r.l.r.l.l.l.l.r.l.l.r.ok :=
  Work.join start.l.r.r.r.r.l.r.l.l.l.l.r.l.l.r (by decide +kernel) part_lrrrrlrllllrllrl part_lrrrrlrllllrllrr

theorem part_lrrrrlrllllrll : start.l.r.r.r.r.l.r.l.l.l.l.r.l.l.ok :=
  Work.join start.l.r.r.r.r.l.r.l.l.l.l.r.l.l (by decide +kernel) part_lrrrrlrllllrlll part_lrrrrlrllllrllr

theorem part_lrrrrlrllllrlrll : start.l.r.r.r.r.l.r.l.l.l.l.r.l.r.l.l.ok := by
  apply Work.checked _ 0x1b4d5a9b50d9b0
  decide +kernel

theorem part_lrrrrlrllllrlrlrl : start.l.r.r.r.r.l.r.l.l.l.l.r.l.r.l.r.l.ok := by
  apply Work.checked _ 0x1ae4d723a70da5ad626cb6a46b935c8365ad6872da46b635c86b369c68b996a7335c2d90d5ab45acda6d1cc23696ad61b2da40d9c5a9cda39c2d9c4736370b67136b1ad5a1b4dac17368e6c20
  decide +kernel
