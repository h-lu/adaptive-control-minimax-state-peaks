module

public import PeakReview.Proofs.MixM2.Part0013

/-! Mixed root 2, leaves 246286 through 263906 of the proposed subdivision.
The unsigned trace checks both children even if an earlier guard could have closed their parent. -/

@[expose] public section

namespace StatePeaks.Proof.Mesh.Fast.M2

set_option maxHeartbeats 40000000
set_option maxRecDepth 32768

theorem part_lllllrlllrrrlrrrlll : start.l.l.l.l.l.r.l.l.l.r.r.r.l.r.r.r.l.l.l.ok := by
  apply Work.checked _ 0x6dc787370366c39ce3cb4399b8e99ce01b39c3671d3a03738dc1c6b636c3671cb4d86cce99ce1b6035cc733a6036e896cb71e33b86d049ba742e71ce1e4735a339ad86d0d78e0d6a5ad649ada410db46e1b8e6d0738e70e67381acd86e3a5d30e746cb9b443746b61b4e71ce343966738db1d0e6c035b36346ad9a61ad9935b321ad9a36b0d5b8d8e6351ad9c69a03c9d1d387336074e8e7435a6b43639731b46adc4db886b638d5733a70e61b72681ad64da8daa750e9c6e598ea074cd8d606d36a369b50da71ce0b96e70d61b362db1ce1cce63a61ac1cba4d65cb486b2da6c6b1a356ccd30d5aa6b504e9d1cb916ccb66c731ad3468d6b4d630d65b2d26d50d6cc9b546b4d820
  decide +kernel

theorem part_lllllrlllrrrlrrrllrlllll : start.l.l.l.l.l.r.l.l.l.r.r.r.l.r.r.r.l.l.r.l.l.l.l.l.ok := by
  apply Work.checked _ 0x1ce39c39d873b036e1bc1cdc1b6c3760dc6e073398d69ad1b360e9b47386b364d99c8d69cb4036b986e3c3761e0d9b1acd86ce39b0d969ac0371b1ce8dc1ce370e71b83671b27336366b1ad01b366c639b1ce1cdc39c1b3635a6c366c6b358d68039e38dc1ab47369b1b60d96c86b3359a363669acd3661ad3581cd9cc3673346b583a7336706ccd69b0d9a73340d69b47386d6359ac366b46b35806f1c3738399a6b0d6d8e1b366e06cd8d8d983669c9a6cd3a5a35c9ad0d66b01ce363670d99b0d98d9b1ce1b361ccd361b3343599ac66cb4e4d663660d9ac6b46d8e1b336635a366b1b41cb35b1b1ad20d9a6c6d361a9b38d358d6c6c3661ab3359a6c9a80
  decide +kernel

theorem part_lllllrlllrrrlrrrllrllllr : start.l.l.l.l.l.r.l.l.l.r.r.r.l.r.r.r.l.l.r.l.l.l.l.r.ok := by
  apply Work.checked _ 0x1adc71cf0e707671b380dce3c70ecd8d03cb71b0c6e71b1ce39c1835b38d91ba66c8733399b86c7321b2d9a6b18e8d6d38c63665acd8da6c34740
  decide +kernel

theorem part_lllllrlllrrrlrrrllrllll : start.l.l.l.l.l.r.l.l.l.r.r.r.l.r.r.r.l.l.r.l.l.l.l.ok :=
  Work.join start.l.l.l.l.l.r.l.l.l.r.r.r.l.r.r.r.l.l.r.l.l.l.l (by decide +kernel) part_lllllrlllrrrlrrrllrlllll part_lllllrlllrrrlrrrllrllllr

theorem part_lllllrlllrrrlrrrllrlllr : start.l.l.l.l.l.r.l.l.l.r.r.r.l.r.r.r.l.l.r.l.l.l.r.ok := by
  apply Work.checked _ 0x1ae70e7c0e72ec6879d11b8d5e38d0e761e70d6cd835b300db8770736c70e9b39c06dcc36b66073a373386b1ae670d9683d3a237386b71b0763c36c71c8ec786cd8d8d9c06e63730d6cd86b9c6c1b334d99a00
  decide +kernel

theorem part_lllllrlllrrrlrrrllrlll : start.l.l.l.l.l.r.l.l.l.r.r.r.l.r.r.r.l.l.r.l.l.l.ok :=
  Work.join start.l.l.l.l.l.r.l.l.l.r.r.r.l.r.r.r.l.l.r.l.l.l (by decide +kernel) part_lllllrlllrrrlrrrllrllll part_lllllrlllrrrlrrrllrlllr

theorem part_lllllrlllrrrlrrrllrllr : start.l.l.l.l.l.r.l.l.l.r.r.r.l.r.r.r.l.l.r.l.l.r.ok := by
  apply Work.checked _ 0x6dc39d1cd5e3303d1b8e6d40e667636b606b9c68f1e1e38dc703b1ce71b81b70f0dc68e6cdb0736c1b3636738359b401af19ec3c0da6ce66c1b39b8783c66a7363c36c71b200ee51db8d8796078f9887636ad0e96e593439d872e906dc71ce1e38e4dc8371e1e3878db0e70f1da1cf039c6c6cd63686e370e6b46d80372cd61cb371b1b8d872e4e71b38035b1b46b61b9e0ee0d69b0f878735b039b47869e8f0e6d01cb4cdc71b8c3573360d9ce1b61b6386c6cd68d9b3836b46b4366731ac1ce3336b1ad1b4d86cd3601ccd8f1e1cb1e339d8781ab678c0d6cd1d61ccd33b1b1c9b4ce435cb39400
  decide +kernel

theorem part_lllllrlllrrrlrrrllrll : start.l.l.l.l.l.r.l.l.l.r.r.r.l.r.r.r.l.l.r.l.l.ok :=
  Work.join start.l.l.l.l.l.r.l.l.l.r.r.r.l.r.r.r.l.l.r.l.l (by decide +kernel) part_lllllrlllrrrlrrrllrlll part_lllllrlllrrrlrrrllrllr

theorem part_lllllrlllrrrlrrrllrlr : start.l.l.l.l.l.r.l.l.l.r.r.r.l.r.r.r.l.l.r.l.r.ok := by
  apply Work.checked _ 0x6f0e36cf1c7381d9ccd3603d8f06dc3b1d8770f60768dad701cd8f1b43a786f483671c763c8e5b200
  decide +kernel

theorem part_lllllrlllrrrlrrrllrl : start.l.l.l.l.l.r.l.l.l.r.r.r.l.r.r.r.l.l.r.l.ok :=
  Work.join start.l.l.l.l.l.r.l.l.l.r.r.r.l.r.r.r.l.l.r.l (by decide +kernel) part_lllllrlllrrrlrrrllrll part_lllllrlllrrrlrrrllrlr

theorem part_lllllrlllrrrlrrrllrr : start.l.l.l.l.l.r.l.l.l.r.r.r.l.r.r.r.l.l.r.r.ok := by
  apply Work.checked _ 0x1d36e3b02d73b23ae41b2db370c78dc786e07b16d9c2079b8d9c60fb883cdc71a1b6738e1dc71b00db1b51b5938db2683673c39e0e7873b073686e370e701f4e2f1e106b39f073c1bc3706e370db46e0e71b8e03a71ce1bd0f60de1cdb03b47a1d8db580e9d1ce86b935a396873b0e760d6b1b46b359801ce38d98d99b30f25d26d8b6c4366c78e19cdb0e760dc1b32dc6e1b06cd8d8b66b46b3613665ad35a201dae4f3341f505cb93c5ec274cd693ae61b86b36620f572820
  decide +kernel

theorem part_lllllrlllrrrlrrrllr : start.l.l.l.l.l.r.l.l.l.r.r.r.l.r.r.r.l.l.r.ok :=
  Work.join start.l.l.l.l.l.r.l.l.l.r.r.r.l.r.r.r.l.l.r (by decide +kernel) part_lllllrlllrrrlrrrllrl part_lllllrlllrrrlrrrllrr

theorem part_lllllrlllrrrlrrrll : start.l.l.l.l.l.r.l.l.l.r.r.r.l.r.r.r.l.l.ok :=
  Work.join start.l.l.l.l.l.r.l.l.l.r.r.r.l.r.r.r.l.l (by decide +kernel) part_lllllrlllrrrlrrrlll part_lllllrlllrrrlrrrllr

theorem part_lllllrlllrrrlrrrlr : start.l.l.l.l.l.r.l.l.l.r.r.r.l.r.r.r.l.r.ok := by
  apply Work.checked _ 0x1e9b8e6787303be283cc76c7878e371c06e9b8dc3b83c7873c1b8e39c00dd8e1d26d9c3366e1b361ad61ac3a5ce3636c20
  decide +kernel

theorem part_lllllrlllrrrlrrrl : start.l.l.l.l.l.r.l.l.l.r.r.r.l.r.r.r.l.ok :=
  Work.join start.l.l.l.l.l.r.l.l.l.r.r.r.l.r.r.r.l (by decide +kernel) part_lllllrlllrrrlrrrll part_lllllrlllrrrlrrrlr

theorem part_lllllrlllrrrlrrrr : start.l.l.l.l.l.r.l.l.l.r.r.r.l.r.r.r.r.ok := by
  apply Work.checked _ 0x1cbd8c6f386c1f3843c6d9e05cdb36e06cc39b8e6e1ce740dd1c6c0eec790e5d68ec820
  decide +kernel

theorem part_lllllrlllrrrlrrr : start.l.l.l.l.l.r.l.l.l.r.r.r.l.r.r.r.ok :=
  Work.join start.l.l.l.l.l.r.l.l.l.r.r.r.l.r.r.r (by decide +kernel) part_lllllrlllrrrlrrrl part_lllllrlllrrrlrrrr

theorem part_lllllrlllrrrlrr : start.l.l.l.l.l.r.l.l.l.r.r.r.l.r.r.ok :=
  Work.join start.l.l.l.l.l.r.l.l.l.r.r.r.l.r.r (by decide +kernel) part_lllllrlllrrrlrrl part_lllllrlllrrrlrrr

theorem part_lllllrlllrrrlr : start.l.l.l.l.l.r.l.l.l.r.r.r.l.r.ok :=
  Work.join start.l.l.l.l.l.r.l.l.l.r.r.r.l.r (by decide +kernel) part_lllllrlllrrrlrl part_lllllrlllrrrlrr

theorem part_lllllrlllrrrl : start.l.l.l.l.l.r.l.l.l.r.r.r.l.ok :=
  Work.join start.l.l.l.l.l.r.l.l.l.r.r.r.l (by decide +kernel) part_lllllrlllrrrll part_lllllrlllrrrlr

theorem part_lllllrlllrrrr : start.l.l.l.l.l.r.l.l.l.r.r.r.r.ok := by
  apply Work.checked _ 0x76cd879c26b390
  decide +kernel

theorem part_lllllrlllrrr : start.l.l.l.l.l.r.l.l.l.r.r.r.ok :=
  Work.join start.l.l.l.l.l.r.l.l.l.r.r.r (by decide +kernel) part_lllllrlllrrrl part_lllllrlllrrrr

theorem part_lllllrlllrr : start.l.l.l.l.l.r.l.l.l.r.r.ok :=
  Work.join start.l.l.l.l.l.r.l.l.l.r.r (by decide +kernel) part_lllllrlllrrl part_lllllrlllrrr

theorem part_lllllrlllr : start.l.l.l.l.l.r.l.l.l.r.ok :=
  Work.join start.l.l.l.l.l.r.l.l.l.r (by decide +kernel) part_lllllrlllrl part_lllllrlllrr

theorem part_lllllrlll : start.l.l.l.l.l.r.l.l.l.ok :=
  Work.join start.l.l.l.l.l.r.l.l.l (by decide +kernel) part_lllllrllll part_lllllrlllr

theorem part_lllllrllr : start.l.l.l.l.l.r.l.l.r.ok := by
  apply Work.checked _ 0x1af5e30c738f43a6d61e0e9d1726b738f0e43659b8dc371b0d99a1ace9a74c74c6b0374de386cf1c06ccd371b1e3639a1b3366396c0d9ccd399a366b00db2e4738d8cd4d7334cd035b363364d99986ad69a636a1ab5d0075ca1da4b9c56e6940e669b638e98e586cdb0e39356356b31b333366c6b1a1aad935996b4d886ad964d5ab21ad536a3a706a86d36732c1ab5cca0
  decide +kernel

theorem part_lllllrll : start.l.l.l.l.l.r.l.l.ok :=
  Work.join start.l.l.l.l.l.r.l.l (by decide +kernel) part_lllllrlll part_lllllrllr

theorem part_lllllrlrlll : start.l.l.l.l.l.r.l.r.l.l.l.ok := by
  apply Work.checked _ 0x6cb54d639c6e19b326d3364ba67243659a6b4b64d568355a6ce3364d5686b2d969a0cd5acc6b46b5384e719ce26ce6c335b11b62e4d5a1cf0ce7139b1cdc1b4738e6c23673866c9e356cc335cc41ad8d8db1b0d99a2db46c6d8d86cce44d6999b4d6a3473336619ad34d35a6b1b0d6999b4c235a56b4a6ad50d9c6cc696ccd9326cd68d8db1c3968cd6a6c6ce191aad4d95aa819ce370b5a714d356a5aaa68d699a3569cad1aad508d5b299ad58ea1ad33916c9ad335a535636662d990
  decide +kernel

theorem part_lllllrlrllr : start.l.l.l.l.l.r.l.r.l.l.r.ok := by
  apply Work.checked _ 0x1ad8b6666b6384d972e48d5a9b332d6c64356ac4d9c5b38e626cb547339c3366c4d6c69ad3616b638da7086cb3558d5a6ab502d66b4b19b2d972a68d684d996cc9b33634b671cc691aad4d56ca86ad896b32d99a64d34d48d569964
  decide +kernel

theorem part_lllllrlrll : start.l.l.l.l.l.r.l.r.l.l.ok :=
  Work.join start.l.l.l.l.l.r.l.r.l.l (by decide +kernel) part_lllllrlrlll part_lllllrlrllr

theorem part_lllllrlrlrlllll : start.l.l.l.l.l.r.l.r.l.r.l.l.l.l.l.ok := by
  apply Work.checked _ 0x1b39c366e0d9b3686d39b0359b8c366c6cd86cda366c1b36366b368366b46d606cd8dc3718db1b6a1cc0e719cb5b1b06d35b306b66356cd360da6e06e370dc61b38d399b0e67386c6ce635b03666c6b4d8da6c0d9b1a6ccd986ce3718d68e6731b3606b3635a6d035ac72d986d8d5b341ad6356cc36b40366c6c6cc69ab3598da8d98e586cad4d4d66c56a74ad03719a6e38c66d8cce993561b536b436364d4d669ad1ab4d5a86d8726d68cc1ab5355aa0
  decide +kernel

theorem part_lllllrlrlrllllr : start.l.l.l.l.l.r.l.r.l.r.l.l.l.l.r.ok := by
  apply Work.checked _ 0x6d8f0d9a366b46e1b30e9b98738d9c1ad8d6c371b80d6e31b361b3369c36706b9c68d69acd668365b358da1ad366d00e999d8e346d339c6c1ace66366c36669ad8d86cd8366b4c6cda706b35b1b4365b6300d9cc73a1b361ccdb0d9b0d9b06da36c36c6d836c6b4e6738c0da6d686e8366d1ad359b306b6366ac1b8d81cce33a71b0da66d361b986ce66cc3ad0768e3986cd9a6cd0dacd0d6cb4750e66c03666ceb1d0e36c61b335a71b06b6370e669b346cd35a0dc71ab4d81b63a5cc6b472d3606b4d5a39ab50371b1a6b26cdc366c36c61b3363935366d86cd86cc1ccd34d935a6c6c8d6674c6b1b26b6635a3906b6363670d9a6366c6c69b235a69a9b4e398d8d906b53359356ca3569b40
  decide +kernel

theorem part_lllllrlrlrllll : start.l.l.l.l.l.r.l.r.l.r.l.l.l.l.ok :=
  Work.join start.l.l.l.l.l.r.l.r.l.r.l.l.l.l (by decide +kernel) part_lllllrlrlrlllll part_lllllrlrlrllllr

theorem part_lllllrlrlrlllr : start.l.l.l.l.l.r.l.r.l.r.l.l.l.r.ok := by
  apply Work.checked _ 0x6cd9b0d69e669d33986b4d6831ad63b3638d9861ceb318dd30371b3684d6c9d8b478ce708da6b61b363a686ea38e4db306d3598d5a0
  decide +kernel

theorem part_lllllrlrlrlll : start.l.l.l.l.l.r.l.r.l.r.l.l.l.ok :=
  Work.join start.l.l.l.l.l.r.l.r.l.r.l.l.l (by decide +kernel) part_lllllrlrlrllll part_lllllrlrlrlllr

theorem part_lllllrlrlrllrl : start.l.l.l.l.l.r.l.r.l.r.l.l.r.l.ok := by
  apply Work.checked _ 0x1ad4d9728da97339c2ece1c43c71ce361b346d31b39b0d9a6cd836731b3398366cce61b41acd6334d6cc6c721b34cd36c6e1b3639c1cb3961ad30d665ccd399a363903569b2b5a586c753a35aa60
  decide +kernel

theorem part_lllllrlrlrllrrl : start.l.l.l.l.l.r.l.r.l.r.l.l.r.r.l.ok := by
  apply Work.checked _ 0x1b38d9b0d9359b346b61b39c360d99b35a86b46c9cd8e3a439c731a6cd8e6c39c39c6e1b06cd6a8d9ad436364ead1d95ad06b5635ab41b8d8735a30369b46d361ccc72d272d3531accd366d1b0d99b30d5a6a3666d386cce61acc1b3398ccd4d659a86cd8d9c2d5354dc6c6cd86b1b26ce398d4d0e5a59a6b358b3540
  decide +kernel

theorem part_lllllrlrlrllrrrl : start.l.l.l.l.l.r.l.r.l.r.l.l.r.r.r.l.ok := by
  apply Work.checked _ 0x7370db0d6c6b61ad35a0db1b61cd8dc1cd8e70d9c720dc69b8dc1ace6364d66e386ce41b34d9b0d9a6cd83669b4d86cd366c0399b49b8da6d06b4d4d69ad41b35366b50e668d726a1ccda4d66a366a6cc6ccd03b1c6d35a366d06e38d371b1a1e370e6c36731ad1ad35a0d9b1cd8736361b36366c39c681b39b0d9b0d69ad1b4d8366d1b3869ac8e71b4e86ce741ad365a359ad06d8d9a6b4366b5a0e668da6731a80
  decide +kernel

theorem part_lllllrlrlrllrrrrll : start.l.l.l.l.l.r.l.r.l.r.l.l.r.r.r.r.l.l.ok := by
  apply Work.checked _ 0x1b6370db1b60e71b63703ad36279c5ce26b1ce398db01e672c6b46b3581ceada0f0796c9ad90ed936a0756a6b1e38e70e71b0db03b4d8d9b1ce361c0eacd36669b4359a6ccd380ead68756b41e703b370d8e8d9ce1b31ec7039d586e1cec370359ace8738d8e71b01d5cc6aec7074cd8e99d381d3a35a6b401b99ce1b1cce70d1b370d8dc6836ad4d66b03738d8b9c6c4dc6c67321b99b173362738e70e6366c68075a6c70e8ed3390f2d8e5b0e707479b1cce61b361e39c380db3634d6351b566a1b66c5a68db34b4d99806ccbc98d9976c70c36ccc6d9986d64dce398d340e6ba86b4d6d00
  decide +kernel

theorem part_lllllrlrlrllrrrrlr : start.l.l.l.l.l.r.l.r.l.r.l.l.r.r.r.r.l.r.ok := by
  apply Work.checked _ 0x1ce3670ee70db0dc9b431d961d6738d361ad371a60ead5a356cb03ce1d83b33661d9c6079c73863ab0ece698db21d6cb1b5079c3a1d8ec07658e3acd6361c79930eca71d66b1b0e3a6036731ccd5c8e5ab439c0
  decide +kernel

theorem part_lllllrlrlrllrrrrl : start.l.l.l.l.l.r.l.r.l.r.l.l.r.r.r.r.l.ok :=
  Work.join start.l.l.l.l.l.r.l.r.l.r.l.l.r.r.r.r.l (by decide +kernel) part_lllllrlrlrllrrrrll part_lllllrlrlrllrrrrlr

theorem part_lllllrlrlrllrrrrr : start.l.l.l.l.l.r.l.r.l.r.l.l.r.r.r.r.r.ok := by
  apply Work.checked _ 0x1ce369b43b3635a361d68766c733986b4d687383cb907659b330eb5839c3b361d981d633cb470eb319d303673873398d5b0d58366ce61b366c1b362d4d96a356a6d40
  decide +kernel

theorem part_lllllrlrlrllrrrr : start.l.l.l.l.l.r.l.r.l.r.l.l.r.r.r.r.ok :=
  Work.join start.l.l.l.l.l.r.l.r.l.r.l.l.r.r.r.r (by decide +kernel) part_lllllrlrlrllrrrrl part_lllllrlrlrllrrrrr

theorem part_lllllrlrlrllrrr : start.l.l.l.l.l.r.l.r.l.r.l.l.r.r.r.ok :=
  Work.join start.l.l.l.l.l.r.l.r.l.r.l.l.r.r.r (by decide +kernel) part_lllllrlrlrllrrrl part_lllllrlrlrllrrrr

theorem part_lllllrlrlrllrr : start.l.l.l.l.l.r.l.r.l.r.l.l.r.r.ok :=
  Work.join start.l.l.l.l.l.r.l.r.l.r.l.l.r.r (by decide +kernel) part_lllllrlrlrllrrl part_lllllrlrlrllrrr

theorem part_lllllrlrlrllr : start.l.l.l.l.l.r.l.r.l.r.l.l.r.ok :=
  Work.join start.l.l.l.l.l.r.l.r.l.r.l.l.r (by decide +kernel) part_lllllrlrlrllrl part_lllllrlrlrllrr

theorem part_lllllrlrlrll : start.l.l.l.l.l.r.l.r.l.r.l.l.ok :=
  Work.join start.l.l.l.l.l.r.l.r.l.r.l.l (by decide +kernel) part_lllllrlrlrlll part_lllllrlrlrllr

theorem part_lllllrlrlrlrllllll : start.l.l.l.l.l.r.l.r.l.r.l.r.l.l.l.l.l.l.ok := by
  apply Work.checked _ 0x6e6368dad31d8369d1d3a0e969a8dc9b1a39c6d361ad1b4d69a36b1b66368356b31b336b1b03671b3606cd8e63635c9b1b381cccd8e666a366730d731a6d8d1b698db0db1b41ad8d35c636b1b878e06b639c35b1cd80d9a6b1ccc6cce4d635a6c0738d9c336b1b4da1b63a741b2d9c3721ce39c0d9a673398e5cc3663671cc0d66b1b1b4da3a70e9c730dc71cc7330d9b1b341b2d366731ccc6b346ccd8d601ccb4d9c6732358d659acd2da646b4359b2d1b5a1ad58e81b4da35ad26b50e9d1b4ea0d74c60
  decide +kernel

theorem part_lllllrlrlrlrlllllr : start.l.l.l.l.l.r.l.r.l.r.l.r.l.l.l.l.l.r.ok := by
  apply Work.checked _ 0x6bb18d74cda60dc9ad683cc6b561ad658eb074e8e983c66c35cf0f071aee18de30d96d8c6b986d8d97338d38369ad9980dbc6072dc6e1cc3a35e31ae61b4e7172d8c35b4c6b5a60e9ae61b4da072e71cc0e719b1ce398e7186b61aec635b358c3749b6983726e986d368396ccd8e1b3669a706b66635acb06b5635ab0da6d60371b1b8e70d80798cdc9d1b4e8e9ad61cda0783cb19b4e39b474e1b8d0ec1ad35a3369b473a1ce3c1b4da39c39b186b36601e38d33b47869cc8e727319a6d936339c43a7473873896a6b358d66b0d9b0d9b12e71ce1a4733352d4d69b1b361a97339c3483566cb51ccb3996a1acb3596a3559acb4074da6b90e9d3683a7474e860
  decide +kernel

theorem part_lllllrlrlrlrlllll : start.l.l.l.l.l.r.l.r.l.r.l.r.l.l.l.l.l.ok :=
  Work.join start.l.l.l.l.l.r.l.r.l.r.l.r.l.l.l.l.l (by decide +kernel) part_lllllrlrlrlrllllll part_lllllrlrlrlrlllllr

theorem part_lllllrlrlrlrllllr : start.l.l.l.l.l.r.l.r.l.r.l.r.l.l.l.l.r.ok := by
  apply Work.checked _ 0x738e66c335d61ae866ccd99b0d99b34cec9c0d9a9d36c0e710
  decide +kernel

theorem part_lllllrlrlrlrllll : start.l.l.l.l.l.r.l.r.l.r.l.r.l.l.l.l.ok :=
  Work.join start.l.l.l.l.l.r.l.r.l.r.l.r.l.l.l.l (by decide +kernel) part_lllllrlrlrlrlllll part_lllllrlrlrlrllllr

theorem part_lllllrlrlrlrlllrl : start.l.l.l.l.l.r.l.r.l.r.l.r.l.l.l.r.l.ok := by
  apply Work.checked _ 0x1ad35ac399d30d935a6ccd986c9b4d699ad8c366b606b4d68cdab470738cdb1c35a0e678c729b331a73398d8d9c6d386b4395b29b1b2b6535a0d99acd13569ab46b4d56a1a8da6b46d26cc0
  decide +kernel

theorem part_lllllrlrlrlrlllrrll : start.l.l.l.l.l.r.l.r.l.r.l.r.l.l.l.r.r.l.l.ok := by
  apply Work.checked _ 0x74db0d72729af1365b886cb69394d96b526cb640
  decide +kernel

theorem part_lllllrlrlrlrlllrrlrll : start.l.l.l.l.l.r.l.r.l.r.l.r.l.l.l.r.r.l.r.l.l.ok := by
  apply Work.checked _ 0x6bc4d4d7931cb690d56cd0d99b38d1a9b335a71b0d66cd06b3634d9b1b0366b1cce6366836719d3a1d3899b3353635a6b4359b1351ccb5b2690d999ad8cd1ad44dc9ad91d3721b1ad98d6cc36a6d436711b3364738ccee276435ac9b1d30d6753a1b538da9d036365a9b1ab2d64d96a1acb53635a1acd359ac3569ab506cd23c9c74e866b64d6a36a6d421b938da70d36cc71d386a3666c8da9c69a66b358d8e62732d69c40
  decide +kernel

theorem part_lllllrlrlrlrlllrrlrlr : start.l.l.l.l.l.r.l.r.l.r.l.r.l.l.l.r.r.l.r.l.r.ok := by
  apply Work.checked _ 0x1acd8d69cc6b934d731b40db58365b2db19cd68e1b321adb4c0d6d31b3369873684da746b98dcc369b473a0768733c70e676383761c6d36c3878ce9c738e9c6ce0781b58ce71cce70d9b06d0d6b19b35a38399b399b0e1b33669cccd1b00da746d3a369b473a01b6368dc9b1e4e8369b1ce1b6636369d036c6ce60d5a729b3670e8e6cd46c3666b4e06cd33671a359b30e66c6b1ad36361b335a681b398d9c6d3600
  decide +kernel

theorem part_lllllrlrlrlrlllrrlrl : start.l.l.l.l.l.r.l.r.l.r.l.r.l.l.l.r.r.l.r.l.ok :=
  Work.join start.l.l.l.l.l.r.l.r.l.r.l.r.l.l.l.r.r.l.r.l (by decide +kernel) part_lllllrlrlrlrlllrrlrll part_lllllrlrlrlrlllrrlrlr

theorem part_lllllrlrlrlrlllrrlrr : start.l.l.l.l.l.r.l.r.l.r.l.r.l.l.l.r.r.l.r.r.ok := by
  apply Work.checked _ 0x1ab6669d3239d16d8e1ab663ad1c74c0
  decide +kernel

theorem part_lllllrlrlrlrlllrrlr : start.l.l.l.l.l.r.l.r.l.r.l.r.l.l.l.r.r.l.r.ok :=
  Work.join start.l.l.l.l.l.r.l.r.l.r.l.r.l.l.l.r.r.l.r (by decide +kernel) part_lllllrlrlrlrlllrrlrl part_lllllrlrlrlrlllrrlrr

theorem part_lllllrlrlrlrlllrrl : start.l.l.l.l.l.r.l.r.l.r.l.r.l.l.l.r.r.l.ok :=
  Work.join start.l.l.l.l.l.r.l.r.l.r.l.r.l.l.l.r.r.l (by decide +kernel) part_lllllrlrlrlrlllrrll part_lllllrlrlrlrlllrrlr

theorem part_lllllrlrlrlrlllrrr : start.l.l.l.l.l.r.l.r.l.r.l.r.l.l.l.r.r.r.ok := by
  apply Work.checked _ 0x763399d39c398760d9c7638d672e61ad80e6799a386ccec66cd8e035ce31ad9c61d935b3306ccce71cc738e707334e586d38359acd634da4359acd8d4d1ad95a039b686f06cda747380
  decide +kernel

theorem part_lllllrlrlrlrlllrr : start.l.l.l.l.l.r.l.r.l.r.l.r.l.l.l.r.r.ok :=
  Work.join start.l.l.l.l.l.r.l.r.l.r.l.r.l.l.l.r.r (by decide +kernel) part_lllllrlrlrlrlllrrl part_lllllrlrlrlrlllrrr

theorem part_lllllrlrlrlrlllr : start.l.l.l.l.l.r.l.r.l.r.l.r.l.l.l.r.ok :=
  Work.join start.l.l.l.l.l.r.l.r.l.r.l.r.l.l.l.r (by decide +kernel) part_lllllrlrlrlrlllrl part_lllllrlrlrlrlllrr

theorem part_lllllrlrlrlrlll : start.l.l.l.l.l.r.l.r.l.r.l.r.l.l.l.ok :=
  Work.join start.l.l.l.l.l.r.l.r.l.r.l.r.l.l.l (by decide +kernel) part_lllllrlrlrlrllll part_lllllrlrlrlrlllr

theorem part_lllllrlrlrlrllr : start.l.l.l.l.l.r.l.r.l.r.l.r.l.l.r.ok := by
  apply Work.checked _ 0x7399ad8e0e6ce9c0db1b1b61acd6359b1b3340ed1e1ce3a369acd80d72738e6c371e39c0db1d83a9d68f30d6a1cdc6c0759365a5b362dc48765c8e6ad9039ae61db0736c39b60dcc6d86cd98db301e339d1ce1ce369d01bc7868e71e3c3c61da1cd74e0e6d983a79873a1b64d6cd0da6d980e6738dc78036c9b668e3b987686e370e9b51ce81b36c03731b78f070738ce6da361e60dc66e70d74e8738da740dcd6806ce639c3c7361b361b8e7036c6c79c373839c6ce1ae70366e4d738035ce1b91b361b8d86b6356b0db1ad60d69b436c6cda1b3606ccd98d9b0db1b46d98db06d38db1d06d368dac6d83671b4e06e4e5cc39c738738e7000eb91dc86dc9b90e5cc6bc61b8ce718e5cd8c00
  decide +kernel

theorem part_lllllrlrlrlrll : start.l.l.l.l.l.r.l.r.l.r.l.r.l.l.ok :=
  Work.join start.l.l.l.l.l.r.l.r.l.r.l.r.l.l (by decide +kernel) part_lllllrlrlrlrlll part_lllllrlrlrlrllr

theorem part_lllllrlrlrlrlrllll : start.l.l.l.l.l.r.l.r.l.r.l.r.l.r.l.l.l.l.ok := by
  apply Work.checked _ 0x73635a6cd8369ad0e6d1b8366cd61cd86e360d6b46c6c9b4d8d0d99b8e36367306b365b306cd669b34366b50733669b4356b435ad1b81cda36371c3671c8366c6ce35a1b398d68d9a6cd1b3606cd98da1b668dad35839c1b34d9b0d66c73398d6835a6cd983a6d46e06b4d96c8d8dc635a6b51b1c8739368d9b0e74e1ce706e4da0d9b26d3661ad3686b4d71b661a36731b35acd0e7035b26b640d666d368d1b2da60d669b1ce398e718e59a1b2d3968d5a367469ce8c736b0d8dd186cb4e5a06ad669a35b303671b1ce70da3661b4e4d9a366c3731cda8dc1b4dc706b93606cce6635a69b9363606ccd5a6c3569b1b8e39396366836a6ad6680d6a732d9c46c6d4d5ac8d86b4d5a8d8dd4700
  decide +kernel
