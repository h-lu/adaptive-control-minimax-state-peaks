module

public import PeakReview.Proofs.MixM2.Part0034

/-! Mixed root 2, leaves 616632 through 633851 of the proposed subdivision.
The unsigned trace checks both children even if an earlier guard could have closed their parent. -/

@[expose] public section

namespace StatePeaks.Proof.Mesh.Fast.M2

set_option maxHeartbeats 40000000
set_option maxRecDepth 32768

theorem part_llrlrlrlllrlrrrrr : start.l.l.r.l.r.l.r.l.l.l.r.l.r.r.r.r.r.ok := by
  apply Work.checked _ 0x7d83b9cd9c6e360373cce60378d9b8dc39b1b806e73671b8d801ce39c2f339c1cec39c39b661cf039b1cd873639b00d6c5d6c371b1ce3706d3639b1b00e71e19ce71ce0e6d8736c1cdb0e6d81cd8e6c39cc73601cce70bcce70738e70e7873839b1cd873639b003ce39c1e26e370dc6e0d5ac8d69b2475cc33671b8d867521f1c763c0e71b439c73873639c1b34ba6c46e2dc48f339c1b39c26e370e71b8356b2365cc900ddbd0786dcd9b3037d00de399ce1b36606db4e81ad2eb61b8e371b8366c733603736731b39806cd9cc535ca3ad1d26ce366c2d1b35cc500
  decide +kernel

theorem part_llrlrlrlllrlrrrr : start.l.l.r.l.r.l.r.l.l.l.r.l.r.r.r.r.ok :=
  Work.join start.l.l.r.l.r.l.r.l.l.l.r.l.r.r.r.r (by decide +kernel) part_llrlrlrlllrlrrrrl part_llrlrlrlllrlrrrrr

theorem part_llrlrlrlllrlrrr : start.l.l.r.l.r.l.r.l.l.l.r.l.r.r.r.ok :=
  Work.join start.l.l.r.l.r.l.r.l.l.l.r.l.r.r.r (by decide +kernel) part_llrlrlrlllrlrrrl part_llrlrlrlllrlrrrr

theorem part_llrlrlrlllrlrr : start.l.l.r.l.r.l.r.l.l.l.r.l.r.r.ok :=
  Work.join start.l.l.r.l.r.l.r.l.l.l.r.l.r.r (by decide +kernel) part_llrlrlrlllrlrrl part_llrlrlrlllrlrrr

theorem part_llrlrlrlllrlr : start.l.l.r.l.r.l.r.l.l.l.r.l.r.ok :=
  Work.join start.l.l.r.l.r.l.r.l.l.l.r.l.r (by decide +kernel) part_llrlrlrlllrlrl part_llrlrlrlllrlrr

theorem part_llrlrlrlllrl : start.l.l.r.l.r.l.r.l.l.l.r.l.ok :=
  Work.join start.l.l.r.l.r.l.r.l.l.l.r.l (by decide +kernel) part_llrlrlrlllrll part_llrlrlrlllrlr

theorem part_llrlrlrlllrrll : start.l.l.r.l.r.l.r.l.l.l.r.r.l.l.ok := by
  apply Work.checked _ 0x1bd0da6b584da35b4e1b36c9b06ad686d49e8e343726b5396cc1acd68dc9a6ad0e1f0e6b44733e474e873a89b643c71e4f8e0ec758375a1c68fa1ce20d66ac6b4e568356b351936cc6b72706b5a1b28355cad350daa4
  decide +kernel

theorem part_llrlrlrlllrrlrl : start.l.l.r.l.r.l.r.l.l.l.r.r.l.r.l.ok := by
  apply Work.checked _ 0x1b552b4b6a95a5acb969a8ada94e5515b54a6aa2
  decide +kernel

theorem part_llrlrlrlllrrlrrl : start.l.l.r.l.r.l.r.l.l.l.r.r.l.r.r.l.ok := by
  apply Work.checked _ 0x6ad668ae5395395a6b1ad4b394d56859ab59a29b52ad50
  decide +kernel

theorem part_llrlrlrlllrrlrrrlll : start.l.l.r.l.r.l.r.l.l.l.r.r.l.r.r.r.l.l.l.ok := by
  apply Work.checked _ 0x7ad83e0f8f07c781e5a6c36e393539681d68f33435b436479c3e383ac7660eb49b5a4683759b307ad0771e0eec63703d8e370d9371c723479c7387389ce370d91a0f33987c67306d8db06ea30f8f07c781e5a68ee334da075a3ccd0da3640d9669b8ad946b3668b4d963a9d6459b29a0d69b2b46cd39572a1acb95a468
  decide +kernel

theorem part_llrlrlrlllrrlrrrllrl : start.l.l.r.l.r.l.r.l.l.l.r.r.l.r.r.r.l.l.r.l.ok := by
  apply Work.checked _ 0x6cd8d93998e7196e28d9b1b626cd8d91b634b66c64365b256d4a69b34e668ccd5b253560da4
  decide +kernel

theorem part_llrlrlrlllrrlrrrllrr : start.l.l.r.l.r.l.r.l.l.l.r.r.l.r.r.r.l.l.r.r.ok := by
  apply Work.checked _ 0x1b673339c60dd66cc0f63ce1d83c79c381ec79c6c1d8f387601e71ce1b31ce39c39c46c3ce39c36c39c738738c3581e678c3ccf61836b1b660ead1d5a86c1dcc6e0f3ce18db03ce371365371c9ca1eb1c76387389ce370d91b03d8cf187c67306d8db06ea303c6cd9b3606e73339981e79c73a0763ce3603cf33b1d80e799ce803cce70ec39c7386cd83661d738738e706d9b06cd80f3b0e3ce1d8707d871d9b0e0756a3cb41b636cc360f8f38760dd8c1ec766c1cece01e71ce1b31ce39c39c46c3ce39c36c39c738738c3581e678c3ccf61836c6d983ab4756a1b00d9b1b3619ca6b4d9a2d1d568ead50d8d353a7586586cd8d98d9365a366c6cd86728db2ad951b65686c6c9d56a36cad48cd1ac0
  decide +kernel

theorem part_llrlrlrlllrrlrrrllr : start.l.l.r.l.r.l.r.l.l.l.r.r.l.r.r.r.l.l.r.ok :=
  Work.join start.l.l.r.l.r.l.r.l.l.l.r.r.l.r.r.r.l.l.r (by decide +kernel) part_llrlrlrlllrrlrrrllrl part_llrlrlrlllrrlrrrllrr

theorem part_llrlrlrlllrrlrrrll : start.l.l.r.l.r.l.r.l.l.l.r.r.l.r.r.r.l.l.ok :=
  Work.join start.l.l.r.l.r.l.r.l.l.l.r.r.l.r.r.r.l.l (by decide +kernel) part_llrlrlrlllrrlrrrlll part_llrlrlrlllrrlrrrllr

theorem part_llrlrlrlllrrlrrrlr : start.l.l.r.l.r.l.r.l.l.l.r.r.l.r.r.r.l.r.ok := by
  apply Work.checked _ 0x1ade707e03b19b67383e700ee1d3b0da86dc706cd5b30d99b318ed1ad487a760db1ad86ccd9a83e1d3b0da839c6cd366b0733399a3647356cc3666cc6039d1ae6367381ce35a39c6cd8355ab06ce743667331c1ae70d9d8371ab50da6b61ab518e9b986cc6ca1d8db0d9ce1cce703671b361ba36366c1d35b0d5b20dc6b98d7381ce3639c6b436436761b3cc1cda365b341b36366c36365ac91ba35d8366b50e6d175206ad662b94d568d69a9ad36459ab5629b4ab540ec7f061b38dc9b0de31c7636a4da0770d6b137239c71ca6a39ce86ccd98d1f0d691d38d93653719a8355cacd40
  decide +kernel

theorem part_llrlrlrlllrrlrrrl : start.l.l.r.l.r.l.r.l.l.l.r.r.l.r.r.r.l.ok :=
  Work.join start.l.l.r.l.r.l.r.l.l.l.r.r.l.r.r.r.l (by decide +kernel) part_llrlrlrlllrrlrrrll part_llrlrlrlllrrlrrrlr

theorem part_llrlrlrlllrrlrrrr : start.l.l.r.l.r.l.r.l.l.l.r.r.l.r.r.r.r.ok := by
  apply Work.checked _ 0x1e637b830da71ce4d86dc70d8ed1ab5273903b86b366278da4738d8e536586ce9b4366733470ee1ab588e9b986ad86ca738e3941aad95a6a0e5d1cb58e71b341b34d5a36c9a72cd0e0dd6b07b0771e0ee3c0db334d61b9c72729b3340dad26f19a686c8f8e1f1e0758eb341b5a4dad23906eccd98375ac0edc63707b1e70e1b981b9c6e26ca738e4e50f5b0e3b1c39c4e71b86c8d81ec678c3e33660db1b60dd461f1e0ee3c0eccd361b9c72729b2d036b49bc669a1b206d8b394dc56ca35a6cd85a6d8b1d3ac32cdc5078ad4d95a9366ad4726a729b8ad948e1ce3c9e70763b0753ac89cd90f61c79c3e383ac766836b49b5a4723e474ec1cea8835a6ac6ad3656a0d666ad35510
  decide +kernel

theorem part_llrlrlrlllrrlrrr : start.l.l.r.l.r.l.r.l.l.l.r.r.l.r.r.r.ok :=
  Work.join start.l.l.r.l.r.l.r.l.l.l.r.r.l.r.r.r (by decide +kernel) part_llrlrlrlllrrlrrrl part_llrlrlrlllrrlrrrr

theorem part_llrlrlrlllrrlrr : start.l.l.r.l.r.l.r.l.l.l.r.r.l.r.r.ok :=
  Work.join start.l.l.r.l.r.l.r.l.l.l.r.r.l.r.r (by decide +kernel) part_llrlrlrlllrrlrrl part_llrlrlrlllrrlrrr

theorem part_llrlrlrlllrrlr : start.l.l.r.l.r.l.r.l.l.l.r.r.l.r.ok :=
  Work.join start.l.l.r.l.r.l.r.l.l.l.r.r.l.r (by decide +kernel) part_llrlrlrlllrrlrl part_llrlrlrlllrrlrr

theorem part_llrlrlrlllrrl : start.l.l.r.l.r.l.r.l.l.l.r.r.l.ok :=
  Work.join start.l.l.r.l.r.l.r.l.l.l.r.r.l (by decide +kernel) part_llrlrlrlllrrll part_llrlrlrlllrrlr

theorem part_llrlrlrlllrrr : start.l.l.r.l.r.l.r.l.l.l.r.r.r.ok := by
  apply Work.checked _ 0x6f8e371e06db4c370db6731ad81b6d20d69a9ae94d680db8e371b835c9d0376eb60786de66ce036ed00e97a39c6e387336701b6b98d6c06b98bb3986e3639c6e0da6c7363680d78e66ce1ccd9c01cce67314d6d28eb619b38d9b0cea46cd9cc501be3371e06dc8dc36d6c741b68359a6b94d600f279c16c9b1acd63669ad0b36b451e70f3836a8ea7584e9e45c8d9b1acd1e3744d8e745c9b066d49acd63666b42c0db4b535ab5a266c899b56a926d6b172d399a269b5ac4c6b4e668b669cc6d8d8d9a1d43635b16b4e5a268750d8db2d4dd496a261d50de4c6c6e5b8e1e4e83686b4d68d9a7a2b41ab4dd49688
  decide +kernel

theorem part_llrlrlrlllrr : start.l.l.r.l.r.l.r.l.l.l.r.r.ok :=
  Work.join start.l.l.r.l.r.l.r.l.l.l.r.r (by decide +kernel) part_llrlrlrlllrrl part_llrlrlrlllrrr

theorem part_llrlrlrlllr : start.l.l.r.l.r.l.r.l.l.l.r.ok :=
  Work.join start.l.l.r.l.r.l.r.l.l.l.r (by decide +kernel) part_llrlrlrlllrl part_llrlrlrlllrr

theorem part_llrlrlrlll : start.l.l.r.l.r.l.r.l.l.l.ok :=
  Work.join start.l.l.r.l.r.l.r.l.l.l (by decide +kernel) part_llrlrlrllll part_llrlrlrlllr

theorem part_llrlrlrllrllll : start.l.l.r.l.r.l.r.l.l.r.l.l.l.l.ok := by
  apply Work.checked _ 0x6cd8e66ce0b5ac4e6b45c8d66b346cd3745a6b05b49ad8d9ac2d0d9c6cd86ce369b066b34d69ad09ae6399b382d9ad11b363b1d616a6e8b50e5a6c75a3b3582b653b1d985ca0b69ad644d99ad361b363745a9ad05b620b55cab53544
  decide +kernel

theorem part_llrlrlrllrlllr : start.l.l.r.l.r.l.r.l.l.r.l.l.l.r.ok := by
  apply Work.checked _ 0x1b9363969b0e71b5a26e47368b64e5a0cd669ac6d2d358d59a13671b361b36366c16b35a6c23966b1d68e2d4ec75a16a1ad2d3658e71729d38b9416b4d96a89b34e76169b2c3966c75a3ad0b53a7585a82d6b44366b61b36366c31ce36b446ce34d5b313a6d85b486b3666c6366d1b3635b0c359b1b38d356cc60726b3662d4da5a36569ab0d95b29acd98b946cb6935a226e4d8d969b4399cda26e46d36c2da4dc5c834d669ad1b4b5358d5a446b4cd35b3168d9d32b650e66cd3346b4d83356a6cd4536969cb1d68ec2b653ad1d45ca1acd9a2d4dac5a3b195b29d9b0ec2b71419ab593596ad220b95a9a9ad698acda54d56a84
  decide +kernel

theorem part_llrlrlrllrlll : start.l.l.r.l.r.l.r.l.l.r.l.l.l.ok :=
  Work.join start.l.l.r.l.r.l.r.l.l.r.l.l.l (by decide +kernel) part_llrlrlrllrllll part_llrlrlrllrlllr

theorem part_llrlrlrllrllrl : start.l.l.r.l.r.l.r.l.l.r.l.l.r.l.ok := by
  apply Work.checked _ 0x6e9ad84dc8e9d85acd9a89cb690f16b98e66cc26e7446b98e6730cd66b46cd36684e745ad366c20b95a6ad1ab5a2ce58da95a84
  decide +kernel

theorem part_llrlrlrllrllrr : start.l.l.r.l.r.l.r.l.l.r.l.l.r.r.ok := by
  apply Work.checked _ 0x7b86379c3e0363671b361b3c63726c13d17336639c6ce08dc671b398738ce639b89b071b4d8e59b0dc5b26e46d68b939609b398e673383359ac6cd3668435b3ce078ce6706cd686cd8db89b4366c6e9d136c82793e70c363671b361b38d9b046cd8e39c63b1ce31b710dc73631d8e718ec7388366b0e745ad366c26e2dc46cd8d9b0b6b136b45c86d368b66c6cd84e716b4d9b08d9b1b3616ca6cd8d9b0b56cc413671b361b8ce3726c1b1b9363966c396e89b91cda2d9396820b5a6b1b34d5a1726b56a2c6ad69a8b3651cb3636966a3716c9b1acd68b5369682d6b344d69ad1b34d6685c8d5a6ad1b2b4d58d5a45c9ab35a6a8b04
  decide +kernel

theorem part_llrlrlrllrllr : start.l.l.r.l.r.l.r.l.l.r.l.l.r.ok :=
  Work.join start.l.l.r.l.r.l.r.l.l.r.l.l.r (by decide +kernel) part_llrlrlrllrllrl part_llrlrlrllrllrr

theorem part_llrlrlrllrll : start.l.l.r.l.r.l.r.l.l.r.l.l.ok :=
  Work.join start.l.l.r.l.r.l.r.l.l.r.l.l (by decide +kernel) part_llrlrlrllrlll part_llrlrlrllrllr

theorem part_llrlrlrllrlr : start.l.l.r.l.r.l.r.l.l.r.l.r.ok := by
  apply Work.checked _ 0x6b5b1b36136e23a6b616ad9a272d90f919ccd98d9c6cd826ba6b611cce639c73382d66b1b34d9a13a6b616b366882e569ad1b562ce5395a13671b4d86e4d8e5b49b416ab5a6a2366c733585b274d6c2d1acd68d69cad42e4d69b358586ce3668d9b1b360b59acd1366c7336616d235a6cb3961acd39d85a6e2c16d89acd5a35a6cb350b905b569272cd8da56a3a6b617272c6b6366b0b4dd160b90
  decide +kernel

theorem part_llrlrlrllrl : start.l.l.r.l.r.l.r.l.l.r.l.ok :=
  Work.join start.l.l.r.l.r.l.r.l.l.r.l (by decide +kernel) part_llrlrlrllrll part_llrlrlrllrlr

theorem part_llrlrlrllrrlllll : start.l.l.r.l.r.l.r.l.l.r.r.l.l.l.l.l.ok := by
  apply Work.checked _ 0x6d66b360e5b31ce366c1c366b1cda30df0e1cb9c74f30d87c06b358d69cad06b4d95a8d9a73a8b4d9434793c8dad0d6b1acd68439e46cd35a366c6b341b38e6c9b0dce1c6d8d6b139b20d66b3506d66cd8396cc738d9c1b07c38f1d3b07670ecd83a759074e3e46e03db07873b4d86d9b40f398d86b99ce6075a3ac88dd3b07670ece0ea75900d69b2ce51cb3539c59b8b10dc59b1d693ad233539d51686d35b0b53968eab51e561c6c9d5a3ad23391b06c8fc3872f91f23707c06b3568d69cb3506b4d95a3669d4ec8b4d94340
  decide +kernel

theorem part_llrlrlrllrrllllr : start.l.l.r.l.r.l.r.l.l.r.r.l.l.l.l.r.ok := by
  apply Work.checked _ 0x6e4ef217e3c3979b0e03b0762dd39730da86d83ba7907a1e3974e878e3ca741ccba710dd3cc36a00f93c5ec380f871be9b6061c7cbd87b037c3e600fe13ec3e00f7d83d983f81f6007f60fc0de3d800f3cc7c701e876f36361f1cd807d0dece0079b0f0f8e31f387361ce0766c696cc8f4ec3a760d93366c690756a3cccb50dd11d3b0ecc7596c0ec7561ad03ce8d5b307b079b1d8db03e39b03ce39c3718e71ce1b234799cc7330ec0d6ce34b664766c68e1d63ab50c3b8c7b1b61e07671a5b23ce8e74366339c690756a3b32d90e74403b17e2e798780f072e5ce3a30ef82733a751d8ead06ba49e36800
  decide +kernel

theorem part_llrlrlrllrrllll : start.l.l.r.l.r.l.r.l.l.r.r.l.l.l.l.ok :=
  Work.join start.l.l.r.l.r.l.r.l.l.r.r.l.l.l.l (by decide +kernel) part_llrlrlrllrrlllll part_llrlrlrllrrllllr

theorem part_llrlrlrllrrlllr : start.l.l.r.l.r.l.r.l.l.r.r.l.l.l.r.ok := by
  apply Work.checked _ 0x1f0bf8472e9c39c7d0dd863c607a7603e4dce067d3cc13bb387b03d3cc0399c7b1e0f0e746c9ce381b8e63ec3d981e9d81b64dccc3a75139b51ce203f11ae670e67d0dd18e600
  decide +kernel

theorem part_llrlrlrllrrlll : start.l.l.r.l.r.l.r.l.l.r.r.l.l.l.ok :=
  Work.join start.l.l.r.l.r.l.r.l.l.r.r.l.l.l (by decide +kernel) part_llrlrlrllrrllll part_llrlrlrllrrlllr

theorem part_llrlrlrllrrllrllll : start.l.l.r.l.r.l.r.l.l.r.r.l.l.r.l.l.l.l.ok := by
  apply Work.checked _ 0x7ccd839ad9b1ccc0dec1dc63719d80f667306dd9b00d99b19a9ad4b51d38b4d1d38d99b19a8d5a6b40e6731da86b35a91b3635a39b18d8d99a1d8f0d8d935686bb2d0eccd88e6731da1acda90da69ad3581aad5239c738d66cd06ed075b3686d836739b307361d330e766c36cd81b9cc6c35cd8e7303ac9d6501e35b3636660e71ce359b340ee386e33b075b3686d836739b07370753a3806d2cd63a7169b8b135b316a6d2d1ce2e4e7168d06cd8d99ac339635a6cd85a8db361bb06c6c9d56a3aa33646b0d9b19cd8c69b3346cd8d99ac33946e3c36371ae1b0d96e235a0d6c90
  decide +kernel

theorem part_llrlrlrllrrllrlllrl : start.l.l.r.l.r.l.r.l.l.r.r.l.l.r.l.l.l.r.l.ok := by
  apply Work.checked _ 0x7e1f03c5eb639cc0f80dc6c9b46da2e4d61ce8da8d69b361a3c6e235b1b361a6d49b68b903cda1d35cc36a1bc7074dcc35ac3669acd61a36c6b5886d6c6ccd98399ce1ce36706ccd66a0f3a1d35cc36a0d73873b06ccd661b34d5366d1a8d91d3730d6cc3669acd4681cad364da969ca72b20
  decide +kernel

theorem part_llrlrlrllrrllrlllrr : start.l.l.r.l.r.l.r.l.l.r.r.l.l.r.l.l.l.r.r.ok := by
  apply Work.checked _ 0x1b38de71b83b39d00ec7ce3700dc71b34d986ccd6366c6cd0d1ce8da8d69b361874d8e634d99b135b1b361a6d486b66738c366c6cd86cd872371c6ccd986ccd6366c6cd0e43659b474d8e70d366c6036cd8d9b0f1b1b3607c38dc6c3d8e1e3703669a9acd8d41b66c6ccd98399ce1ce36706cd359a81b8cd9a66cd8e0e66c746ce63b06c8d7386ec1b335986cd35366c6a3641dd1b873c0f61e1bc1b335a34e9d036cd8d9b0dc6c6cd81f0e371b0f63c1e3703669aa72d363503b3a39c1ce3b0f1c3d41b8cd9a66cd8e0e66c7473398ec1b301b34d62d36a5a3695a9366c59ca6ad3568b51b2cda520
  decide +kernel

theorem part_llrlrlrllrrllrlllr : start.l.l.r.l.r.l.r.l.l.r.r.l.l.r.l.l.l.r.ok :=
  Work.join start.l.l.r.l.r.l.r.l.l.r.r.l.l.r.l.l.l.r (by decide +kernel) part_llrlrlrllrrllrlllrl part_llrlrlrllrrllrlllrr

theorem part_llrlrlrllrrllrlll : start.l.l.r.l.r.l.r.l.l.r.r.l.l.r.l.l.l.ok :=
  Work.join start.l.l.r.l.r.l.r.l.l.r.r.l.l.r.l.l.l (by decide +kernel) part_llrlrlrllrrllrllll part_llrlrlrllrrllrlllr

theorem part_llrlrlrllrrllrllrl : start.l.l.r.l.r.l.r.l.l.r.r.l.l.r.l.l.r.l.ok := by
  apply Work.checked _ 0x1ce39c6b3660f46da0ece6c36c1cf1cd9839c3a706ecd86da6c0d7366361b39b31cd981d4ea039ad9a6cd81ce39c6b36681dc63719d83b366d0db0739cd9839b0e6603966a738b4d961ad4b53658d56a738ad0366b1b335a1a6cc9ad366c2d1b54d8d3653ab52765467286cd8d68db1cd0d8d99a366c6ccd619ca3d3a1a6ca7533634d941b48f871e3b1d983b361d9b073a0e71d3cc36078db43e0e766c36cd81b9cc6c35cd98e7303ac9d5078ec7983b38766c1d3a806b4d95a8d5a6e2d36581b8b363ac9d5a45a9d3a8b435a6cd85a6e2c795a936ce2a34d94eb2756919a8390
  decide +kernel

theorem part_llrlrlrllrrllrllrr : start.l.l.r.l.r.l.r.l.l.r.r.l.l.r.l.l.r.r.ok := by
  apply Work.checked _ 0x7dc1e60dc5eb639d03f00e71b626e46da2e4e5874e8da8d69b361371b48d6c6cd871b526da2e40f4d6c1b635cc36a1e37470763730d6a3669acd61a3c71ab6621cd9b1b33660e6738738d9c1b34d66a0f35a1b635cc36a0e7386e1b34d661b34d68d9b1a36474dcc35a8d9a6b358681cad358da96729ab20f2791b34d68da6c6b341b38e6c9b439e8e1b1e38d5b3139b20d5acd40
  decide +kernel

theorem part_llrlrlrllrrllrllr : start.l.l.r.l.r.l.r.l.l.r.r.l.l.r.l.l.r.ok :=
  Work.join start.l.l.r.l.r.l.r.l.l.r.r.l.l.r.l.l.r (by decide +kernel) part_llrlrlrllrrllrllrl part_llrlrlrllrrllrllrr

theorem part_llrlrlrllrrllrll : start.l.l.r.l.r.l.r.l.l.r.r.l.l.r.l.l.ok :=
  Work.join start.l.l.r.l.r.l.r.l.l.r.r.l.l.r.l.l (by decide +kernel) part_llrlrlrllrrllrlll part_llrlrlrllrrllrllr

theorem part_llrlrlrllrrllrlrl : start.l.l.r.l.r.l.r.l.l.r.r.l.l.r.l.r.l.ok := by
  apply Work.checked _ 0x1d7ce1e701be700fb41f81cbec6d81f380372ee747381cd9ce339c606fc31d9b1b603bc3e07d3683ed03ad8d6c01dce38e67380e7b6360fc31da6d8007bcc780fa0fdbb1d80fd803be3ce307ec1ec007fd83ec07ec0079c3ce3639c60dd9a733603f219ce39c39c7981e71b383d9b03a9d46e07e706dce03f339c0366ccd933666ca1cce6ccd9303ce39c39c6c33b1d873a1d8ec3861e71ce1ce361cc1d5a8ead436039b719b3079c3ce339c60779c1bc0f6c6d0f8da076c6d80fc86733b0dc7981d69ad1b383da6c0eb1d61ba000
  decide +kernel

theorem part_llrlrlrllrrllrlrrll : start.l.l.r.l.r.l.r.l.l.r.r.l.l.r.l.r.r.l.l.ok := by
  apply Work.checked _ 0x1f2f61ed80df83d9b003f8787d83e00f76b1e7183f83b00f4f63b6039f8799800f3738ec701e5876f370e61f1cdc01cf61ecc01f1b43e0f7436c387ce1b3707c3c07746e8725ce323d8ec3b1d83718cdd1b87241d5a35ce32d43974874f30ed3479c65b40ec7586c0f38d66cd076d079b61e70e6e03e39b603ce39c39c633b1d874ec1ba31879c738738c6c0d6cd8d2e7191b36cd8d21d63ab50c3e3c387ce1cdc1e3c0771b8725ce323d3b0e9d83718cdc6e1c90765a3738cb6439d100
  decide +kernel

theorem part_llrlrlrllrrllrlrrlr : start.l.l.r.l.r.l.r.l.l.r.r.l.l.r.l.r.r.l.r.ok := by
  apply Work.checked _ 0x1fcc780f83f7b1d80fd803bb670f38d81fb06d7001fdd9b01fb001e70e733639c6c0f87669b3603e1738e70e71ce07b30f66c0ea751b07e706dd3b00fce0366ccd53666a1cce6ccd503ce39c39c633b1c74e1d8e3187c738e70e718c1e56a3ab50d80e6b9c66e3079c3ccd8e7181e786f03e6c1ed07a6d80fa1738e70e71e607b30f66c0ea751b800
  decide +kernel

theorem part_llrlrlrllrrllrlrrl : start.l.l.r.l.r.l.r.l.l.r.r.l.l.r.l.r.r.l.ok :=
  Work.join start.l.l.r.l.r.l.r.l.l.r.r.l.l.r.l.r.r.l (by decide +kernel) part_llrlrlrllrrllrlrrll part_llrlrlrllrrllrlrrlr

theorem part_llrlrlrllrrllrlrrr : start.l.l.r.l.r.l.r.l.l.r.r.l.l.r.l.r.r.r.ok := by
  apply Work.checked _ 0x72fb1d81f380d97ce8dd07c78039e1f60e0
  decide +kernel

theorem part_llrlrlrllrrllrlrr : start.l.l.r.l.r.l.r.l.l.r.r.l.l.r.l.r.r.ok :=
  Work.join start.l.l.r.l.r.l.r.l.l.r.r.l.l.r.l.r.r (by decide +kernel) part_llrlrlrllrrllrlrrl part_llrlrlrllrrllrlrrr

theorem part_llrlrlrllrrllrlr : start.l.l.r.l.r.l.r.l.l.r.r.l.l.r.l.r.ok :=
  Work.join start.l.l.r.l.r.l.r.l.l.r.r.l.l.r.l.r (by decide +kernel) part_llrlrlrllrrllrlrl part_llrlrlrllrrllrlrr

theorem part_llrlrlrllrrllrl : start.l.l.r.l.r.l.r.l.l.r.r.l.l.r.l.ok :=
  Work.join start.l.l.r.l.r.l.r.l.l.r.r.l.l.r.l (by decide +kernel) part_llrlrlrllrrllrll part_llrlrlrllrrllrlr
