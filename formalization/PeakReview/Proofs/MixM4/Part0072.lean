module

public import PeakReview.Proofs.MixM4.Part0071

/-! Mixed root 4, leaves 1414841 through 1433997 of the proposed subdivision.
The unsigned trace checks both children even if an earlier guard could have closed their parent. -/

@[expose] public section

namespace StatePeaks.Proof.Mesh.Fast.M4

set_option maxHeartbeats 40000000
set_option maxRecDepth 32768

theorem part_lrlrlrrrlrrrl : start.l.r.l.r.l.r.r.r.l.r.r.r.l.ok := by
  apply Work.checked _ 0x1d5d1cb67033b1e0ed69ad0675a746ce366c0e0f5ad1d07a1e71b3618eb4d935a6c0f92759ad1ad9c00d9b1b361cb6706e631ad35a3669b360e66cd86d072d9c3c8e4d66b46cd9a1ae6381b3639c730d9b1acd60d9c6d361ae60d69b46cd8d9b06cd8d66c3671b360366c6cd86ce366c1b3670e86b4d68d9b1b360d9b1b361ae700766ce1c63d28e66cd8669b36366c39c3711e4ae66cd86d87203a746e873666cd86cd983b366b039b36636c1da6d80ec6cd8d9b0d99b36075acd9b01d8d9b1b361b366c0ecd9b340366c6b61d2735b1c1b63a339c86b4d98d66c399b3618e9b34d9b0dc0d9ad1b3586b98c76366cc6d800
  decide +kernel

theorem part_lrlrlrrrlrrrr : start.l.r.l.r.l.r.r.r.l.r.r.r.r.ok := by
  apply Work.checked _ 0x1b633b5a6b418dd3463cb89e9a6c1ad94e8366c731b361b38d8c6b66c366c6c7381b36366c366c6cd8399b387435a6d1b36366c1b36366c366ce01ce398ec78359b0d69b1b2d91ce0d6cd86b36359b0d9b01ae2cd9c6c69a3959b2b40dcd9b1b1b0ed83a6cd366c366cd81db3580ea6cd8d9b0d9a6c1dad0359a6c6b89cd99b1b06ab94db280
  decide +kernel

theorem part_lrlrlrrrlrrr : start.l.r.l.r.l.r.r.r.l.r.r.r.ok :=
  Work.join start.l.r.l.r.l.r.r.r.l.r.r.r (by decide +kernel) part_lrlrlrrrlrrrl part_lrlrlrrrlrrrr

theorem part_lrlrlrrrlrr : start.l.r.l.r.l.r.r.r.l.r.r.ok :=
  Work.join start.l.r.l.r.l.r.r.r.l.r.r (by decide +kernel) part_lrlrlrrrlrrl part_lrlrlrrrlrrr

theorem part_lrlrlrrrlr : start.l.r.l.r.l.r.r.r.l.r.ok :=
  Work.join start.l.r.l.r.l.r.r.r.l.r (by decide +kernel) part_lrlrlrrrlrl part_lrlrlrrrlrr

theorem part_lrlrlrrrl : start.l.r.l.r.l.r.r.r.l.ok :=
  Work.join start.l.r.l.r.l.r.r.r.l (by decide +kernel) part_lrlrlrrrll part_lrlrlrrrlr

theorem part_lrlrlrrrrl : start.l.r.l.r.l.r.r.r.r.l.ok := by
  apply Work.checked _ 0x1ab5c53d28dd456d53aa3556caf148c8c
  decide +kernel

theorem part_lrlrlrrrrrl : start.l.r.l.r.l.r.r.r.r.r.l.ok := by
  apply Work.checked _ 0x6
  decide +kernel

theorem part_lrlrlrrrrrrlll : start.l.r.l.r.l.r.r.r.r.r.r.l.l.l.ok := by
  apply Work.checked _ 0x1ab356356ac3659ad2d8397239c6d19a3599b3586cd8cd9ce06ce6356371b3981ab6635ac1ad364d5ac35a0e99b3663b07a46b6386c6ce3366c359b30d9b19b6366c1ab39c7380d69c9acd998d6c0d969b33646ad680d6966b933586acd99a1cc9ab64da396669b3398cd60e9c75381b4da34d366b51b8686b366c36670e71acd9b0359b31cd98359ac4d9b1b386c7363671cc1b36366c366c6c3a761b36366c06cb365b0d59b34d80d5a9b1acd58729ad38d96c9b4365b203ce2f44d4d1ab359b19a6a0
  decide +kernel

theorem part_lrlrlrrrrrrllr : start.l.r.l.r.l.r.r.r.r.r.r.l.l.r.ok := by
  apply Work.checked _ 0x1b33d1e0d5b26d61b63b1b3606cd5c8db39b01d66c3ac0ecd1e33e18f86371ad1d86d380df11dc8cdb1d8d9b41e0f5887a3b86770e1ec33ad861acec3b0db1b361d872ce6c00e9d86cd97236cd6c0ec9e0eb136c9d9c721e5b0eb6366c0759b43ab5a01d3b0d99c9b6389e70cd98e6e1cd39c1e6c1d36668ec00f8b4eb47617ad086b4d68e9e1cc66acd66359b0c0
  decide +kernel

theorem part_lrlrlrrrrrrll : start.l.r.l.r.l.r.r.r.r.r.r.l.l.ok :=
  Work.join start.l.r.l.r.l.r.r.r.r.r.r.l.l (by decide +kernel) part_lrlrlrrrrrrlll part_lrlrlrrrrrrllr

theorem part_lrlrlrrrrrrlr : start.l.r.l.r.l.r.r.r.r.r.r.l.r.ok := by
  apply Work.checked _ 0x6b4d68d9975c363ace823d2e93748359ac6cd61ace3ace476c19b33660335a74ceb0b646d687a5c8ea1acd63ac7466cc6cb6436672b935818
  decide +kernel

theorem part_lrlrlrrrrrrl : start.l.r.l.r.l.r.r.r.r.r.r.l.ok :=
  Work.join start.l.r.l.r.l.r.r.r.r.r.r.l (by decide +kernel) part_lrlrlrrrrrrll part_lrlrlrrrrrrlr

theorem part_lrlrlrrrrrrr : start.l.r.l.r.l.r.r.r.r.r.r.r.ok := by
  apply Work.checked _ 0x75a2fc2f5610baa5f45a684d763b0d66d09b99cc731cd81f624f338e6730f38072b33566d879ce06b4d58f1ad81eb039cce63b18d9a71b3807ad0738d68b4d66c6b61ce1ae23d25a9b38d69b0f383690d6a746ad61d1ae29acd8d5b0d69ac6cd835a6b4369c6b460f503f9c22f5a2d9ce7077209e6731e33b1878b69c7807cba6783e203e88f9c2e45cad69c8ba535a6b46ccd8d5b072d69d06ada68e83cb5a743c8da507aa40
  decide +kernel

theorem part_lrlrlrrrrrr : start.l.r.l.r.l.r.r.r.r.r.r.ok :=
  Work.join start.l.r.l.r.l.r.r.r.r.r.r (by decide +kernel) part_lrlrlrrrrrrl part_lrlrlrrrrrrr

theorem part_lrlrlrrrrr : start.l.r.l.r.l.r.r.r.r.r.ok :=
  Work.join start.l.r.l.r.l.r.r.r.r.r (by decide +kernel) part_lrlrlrrrrrl part_lrlrlrrrrrr

theorem part_lrlrlrrrr : start.l.r.l.r.l.r.r.r.r.ok :=
  Work.join start.l.r.l.r.l.r.r.r.r (by decide +kernel) part_lrlrlrrrrl part_lrlrlrrrrr

theorem part_lrlrlrrr : start.l.r.l.r.l.r.r.r.ok :=
  Work.join start.l.r.l.r.l.r.r.r (by decide +kernel) part_lrlrlrrrl part_lrlrlrrrr

theorem part_lrlrlrr : start.l.r.l.r.l.r.r.ok :=
  Work.join start.l.r.l.r.l.r.r (by decide +kernel) part_lrlrlrrl part_lrlrlrrr

theorem part_lrlrlr : start.l.r.l.r.l.r.ok :=
  Work.join start.l.r.l.r.l.r (by decide +kernel) part_lrlrlrl part_lrlrlrr

theorem part_lrlrl : start.l.r.l.r.l.ok :=
  Work.join start.l.r.l.r.l (by decide +kernel) part_lrlrll part_lrlrlr

theorem part_lrlrrll : start.l.r.l.r.r.l.l.ok := by
  apply Work.checked _ 0x7c58ad9ada66d2314f166b5e3398739c19d4d5ca21b3636a6db1415ab4ce93566b22daa7128
  decide +kernel

theorem part_lrlrrlrllll : start.l.r.l.r.r.l.r.l.l.l.l.ok := by
  apply Work.checked _ 0x6b5366a36a3671b63a1b0e5a635acc6a9cae53586c8d599aac39b15aa6d362b544d8e66ac59a9ab351ab4ad3524
  decide +kernel

theorem part_lrlrrlrlllrl : start.l.r.l.r.r.l.r.l.l.l.r.l.ok := by
  apply Work.checked _ 0x1b4d9ad0b4d6968d69b25c9359ad46b35a85b26cd5a369acd50b946b6366c35b1b360ce71359ac6cb46b35866d882
  decide +kernel

theorem part_lrlrrlrlllrrl : start.l.r.l.r.r.l.r.l.l.l.r.r.l.ok := by
  apply Work.checked _ 0x6d8
  decide +kernel

theorem part_lrlrrlrlllrrrll : start.l.r.l.r.r.l.r.l.l.l.r.r.r.l.l.ok := by
  apply Work.checked _ 0x1cb70da6cd8399a6cd835b46cb5b06cd98e6b60366c71b6386cd8d9c1b36363635b03666d61ad8d86b361b363670db1b3360d99ce1cb6072d366730d66cc6e1b631b36c366c039c569b70ad46cad4d95a8732b4d9b15a8d9b169cce62b6503669b1a7370d8d986b4d359a1b333669b1b237319b34d41b358d9ad03572d1cb4da1ad8cdb1b1ad8db0366c746d38da6d01b35ad8366cd86d5b01b334d66c6c39731b3660d99a6cb581cb4b671b361724db45e24d5b315b29aab506d363663671ad87386cc39ad86b91b6360e5a6cd86b346cb98d98366a6ad40
  decide +kernel

theorem part_lrlrrlrlllrrrlr : start.l.r.l.r.r.l.r.l.l.l.r.r.r.l.r.ok := by
  apply Work.checked _ 0x6d366c39b439b46d0d9b46e1b638359b31b4d9ac1b4d9c39b06cd9a39b439b46e0366c6b6361b358d69ad41b36366c366c1b36359b0db1acd6836c6cd86b41b3366d0d96e0d99cc6cd8366c6cc6cd6359a6cd81b36366c36c7380355a6cab951cab953655b362c83719a72b473634d371c6c873334e6c6c6a36669b36363641ad0db1b46cc6ce3946d8dc371d0d9a1ad8d9b0d6b58366b61ad0d9ad1ad1b6388d9b1b361ad369b306b4d9b0d9ad81b358dad0e6b46b901ad62e566d8b39611ab354d9c6a6b43715ca6cad46cd6c35a36636c6d1b2839720
  decide +kernel

theorem part_lrlrrlrlllrrrl : start.l.r.l.r.r.l.r.l.l.l.r.r.r.l.ok :=
  Work.join start.l.r.l.r.r.l.r.l.l.l.r.r.r.l (by decide +kernel) part_lrlrrlrlllrrrll part_lrlrrlrlllrrrlr

theorem part_lrlrrlrlllrrrr : start.l.r.l.r.r.l.r.l.l.l.r.r.r.r.ok := by
  apply Work.checked _ 0x1acd8d64dc71b31b3391b6370d9c366c0da6b3568359a9acd6399a6b06d0d69b1b2726b4d4d0d6d1acd86cd86ae272b4d35691b334d68d64da84
  decide +kernel

theorem part_lrlrrlrlllrrr : start.l.r.l.r.r.l.r.l.l.l.r.r.r.ok :=
  Work.join start.l.r.l.r.r.l.r.l.l.l.r.r.r (by decide +kernel) part_lrlrrlrlllrrrl part_lrlrrlrlllrrrr

theorem part_lrlrrlrlllrr : start.l.r.l.r.r.l.r.l.l.l.r.r.ok :=
  Work.join start.l.r.l.r.r.l.r.l.l.l.r.r (by decide +kernel) part_lrlrrlrlllrrl part_lrlrrlrlllrrr

theorem part_lrlrrlrlllr : start.l.r.l.r.r.l.r.l.l.l.r.ok :=
  Work.join start.l.r.l.r.r.l.r.l.l.l.r (by decide +kernel) part_lrlrrlrlllrl part_lrlrrlrlllrr

theorem part_lrlrrlrlll : start.l.r.l.r.r.l.r.l.l.l.ok :=
  Work.join start.l.r.l.r.r.l.r.l.l.l (by decide +kernel) part_lrlrrlrllll part_lrlrrlrlllr

theorem part_lrlrrlrllr : start.l.r.l.r.r.l.r.l.l.r.ok := by
  apply Work.checked _ 0x1acd35ce166a36c59ca3669ad359a1d1b35b09ad2cd60bcab5136a6d1ad536a16729aae54d5ca8d5a6ce70cd46ad3656a0e3394738da6c2ce535a9ad1ab568d5ad0667286acd5a8d5ab435a6ccd1ab3666a0d9369b46b58d684d95a9b38d9b0e4d946cad4d9ce196ca1cce70d366369b1b4da1b62733670d0d6c69a9b36366c364d9cc681cdc26ad535aa3566ad1ab395a0c35aa6b51acd5a3a5869cce62c6cb4cda5728d666ad30d95a9ce3670e4d946ad4d95b2837384da9b46ad58d6a8581c6e55ca9cab9508db45c9a6b4d1ad2d39626cd635a6cd0e39c4d9369b3619b89a8d5a72cc6b4e63666c9cb906e1ad1b4d9ab43346ce3a63396935a0786d538db8ad47508
  decide +kernel

theorem part_lrlrrlrll : start.l.r.l.r.r.l.r.l.l.ok :=
  Work.join start.l.r.l.r.r.l.r.l.l (by decide +kernel) part_lrlrrlrlll part_lrlrrlrllr

theorem part_lrlrrlrlrl : start.l.r.l.r.r.l.r.l.r.l.ok := by
  apply Work.checked _ 0x1b63633b1b68635b3636364766c36cd835b1b80d71b19ad9b1b20f324e75a1789b363b0e71d836b46b9b03966c6ccd9c3b073733406d6c35ce0ceb91d99b3063c5b8d8d9b0da6e1ac1cf0db60e6cd9b0db0359cd986b4e7007a8b74ced0c0eb2e935a6c9ab5399b039c73835a66b4d91ce0d9b19ad69a13ab9936730d6b26cce6079c1d32e65a9b8d8d61b362d9c4db1a6d8d980e5ce06b3698e36b613ad9361e7039c72c79b1b074e1ad69a6cd800f1e1d869b8b66c6b6361ad8d9c1cd8ec39c0735cd8a1b949ae5a7627386ad93953671cc6b073872ad54db0762b5aa20
  decide +kernel

theorem part_lrlrrlrlrrl : start.l.r.l.r.r.l.r.l.r.r.l.ok := by
  apply Work.checked _ 0x1d3a34cf91e0db89cb8dd8706cda366b4d9b01b8dc371b81b2d9b46c1b2e6a6c6c8d9726c9acd36426ce9c35a366b4e66c1ad3a8ec6cb476039c738738e7036b535a6cc37271b663c06cd8e71ce0365a76358e70e6cd86e0ec6cd873873b60dd80762ec4d761b83a5d89e8dd80d959cac6ce3535686ce32d958db1ad1b326d3636501dc6e1e1e30e5c9c6ec386d334da66cc00d9bc86e73853738e71ce0b9c73840
  decide +kernel

theorem part_lrlrrlrlrrrll : start.l.r.l.r.r.l.r.l.r.r.r.l.l.ok := by
  apply Work.checked _ 0x1dce2f139c5ce20
  decide +kernel

theorem part_lrlrrlrlrrrlrll : start.l.r.l.r.r.l.r.l.r.r.r.l.r.l.l.ok := by
  apply Work.checked _ 0x1bc92e6c763586cd8ec6b0738d970e71ce03ca791b2d9356c8d9a7361b34d9b00ecd875b06cd8e3b36076730e5b3983ccd86b9c73806b66c6c3ad8c366761cb66c6d8079c5e2732e711d8d8ec70d6c6c76c39c00e5e316cd8db1b34366a6d8d6839b1ce1ce35b01cb93972371c6b70355b26b3546b3668db1b406d4bb1b361d68d96d074d9a3b1b3606cd3b0d99d6c0e6b1b33b00f29f11cd2e69355d348d66c72d8e706b36366c73400
  decide +kernel

theorem part_lrlrrlrlrrrlrlr : start.l.r.l.r.r.l.r.l.r.r.r.l.r.l.r.ok := by
  apply Work.checked _ 0x7c53bc239a5cd26ab9991b36398d99b1cd0d9a6a6ccd8e680e70f38bc4e725ce239738e70738766c6cd83c1b336730e68e5b36366c1ce01e0f172746f0f83786f01ab3593ab0d99a9b34d46b5366a0739c1d3c8e665ce49ab4d91b366c39a365b361ce4359ac6b8e66039c0
  decide +kernel

theorem part_lrlrrlrlrrrlrl : start.l.r.l.r.r.l.r.l.r.r.r.l.r.l.ok :=
  Work.join start.l.r.l.r.r.l.r.l.r.r.r.l.r.l (by decide +kernel) part_lrlrrlrlrrrlrll part_lrlrrlrlrrrlrlr

theorem part_lrlrrlrlrrrlrr : start.l.r.l.r.r.l.r.l.r.r.r.l.r.r.ok := by
  apply Work.checked _ 0x1
  decide +kernel

theorem part_lrlrrlrlrrrlr : start.l.r.l.r.r.l.r.l.r.r.r.l.r.ok :=
  Work.join start.l.r.l.r.r.l.r.l.r.r.r.l.r (by decide +kernel) part_lrlrrlrlrrrlrl part_lrlrrlrlrrrlrr

theorem part_lrlrrlrlrrrl : start.l.r.l.r.r.l.r.l.r.r.r.l.ok :=
  Work.join start.l.r.l.r.r.l.r.l.r.r.r.l (by decide +kernel) part_lrlrrlrlrrrll part_lrlrrlrlrrrlr

theorem part_lrlrrlrlrrrr : start.l.r.l.r.r.l.r.l.r.r.r.r.ok := by
  apply Work.checked _ 0x1ea70cd78e39a1ad6686d87c4ce71b8738e9c0ea99ad359a3566cd40e706e6c4e5763b0e7036c9ab2e569ab03c79c0738b7613669b1b26e398d9c730d9c7340e5a7272f139c1ad364d5a9acd80f1c5b34d8d91cb4e4d69a80e79c7385ce20
  decide +kernel

theorem part_lrlrrlrlrrr : start.l.r.l.r.r.l.r.l.r.r.r.ok :=
  Work.join start.l.r.l.r.r.l.r.l.r.r.r (by decide +kernel) part_lrlrrlrlrrrl part_lrlrrlrlrrrr

theorem part_lrlrrlrlrr : start.l.r.l.r.r.l.r.l.r.r.ok :=
  Work.join start.l.r.l.r.r.l.r.l.r.r (by decide +kernel) part_lrlrrlrlrrl part_lrlrrlrlrrr

theorem part_lrlrrlrlr : start.l.r.l.r.r.l.r.l.r.ok :=
  Work.join start.l.r.l.r.r.l.r.l.r (by decide +kernel) part_lrlrrlrlrl part_lrlrrlrlrr

theorem part_lrlrrlrl : start.l.r.l.r.r.l.r.l.ok :=
  Work.join start.l.r.l.r.r.l.r.l (by decide +kernel) part_lrlrrlrll part_lrlrrlrlr

theorem part_lrlrrlrrlll : start.l.r.l.r.r.l.r.r.l.l.l.ok := by
  apply Work.checked _ 0x1d968ccd699ad235b3361b8e70d8de18d96a741cd58765356aa26b3350
  decide +kernel

theorem part_lrlrrlrrllrll : start.l.r.l.r.r.l.r.r.l.l.r.l.l.ok := by
  apply Work.checked _ 0x1ab353659b2c6cb3560
  decide +kernel

theorem part_lrlrrlrrllrlrlll : start.l.r.l.r.r.l.r.r.l.l.r.l.r.l.l.l.ok := by
  apply Work.checked _ 0x1aada6d51b1b358d8356e5a1b2d39e1b86cd8e6c06e75a06d98d6ccc351cae5371c6e3856ce366c28da5ba48d55acc96ab6649ab540
  decide +kernel

theorem part_lrlrrlrrllrlrllr : start.l.r.l.r.r.l.r.r.l.l.r.l.r.l.l.r.ok := by
  apply Work.checked _ 0x1ab9636673386e3636673035696cd26b62d9b10eb1b5a1b4dad10d5a6d986cd8e6359ac6d0d6873659a83599ac73331ab51b370d66cc3666c6d8d8359b16b3621ab99b0d999b30d6a6cd2d9a41acd6359ac6d1b38c6c3b1b3364d603671cce1b33636c6cd81b3636c39b46cd81b34e6730d9b46ccd9ac074e33713666c6c6b3663703c666ccd8d81ad8b59b12d6935ad25ad92355aa6b49aab541b3398db1b360d9b1b31cdb039b46cd86ce3666c0dc71b3361b38dc36c6c1ce3399a6cd8e6836c9d3661b3680dc5a6cd98dc36c7074d8cda4d9b1cd86b363700e65cc96b49b32d992d5a91ab535a356a6c80
  decide +kernel

theorem part_lrlrrlrrllrlrll : start.l.r.l.r.r.l.r.r.l.l.r.l.r.l.l.ok :=
  Work.join start.l.r.l.r.r.l.r.r.l.l.r.l.r.l.l (by decide +kernel) part_lrlrrlrrllrlrlll part_lrlrrlrrllrlrllr

theorem part_lrlrrlrrllrlrlrl : start.l.r.l.r.r.l.r.r.l.l.r.l.r.l.r.l.ok := by
  apply Work.checked _ 0x1b334d5a9b18d966d4d872b6d14d4d5b5a326d03b1b36c1cdc1cd635b60dc1e3ad0d66b1ad8d9b03b1b36b40d9a73346d6c35b3981b3b5a01cb2d39725a36d16e25ae49ad366c339ad84b97240
  decide +kernel

theorem part_lrlrrlrrllrlrlrrl : start.l.r.l.r.r.l.r.r.l.l.r.l.r.l.r.r.l.ok := by
  apply Work.checked _ 0x6ad68d9b1b383666cc6d366c0db1ad686cd68e6d0399b1b38db1e06ada366c6cd81b36366c35b1b2d6c0366c6ccd87363636c9b1b381b363672d0d9b1c7334d99b4e01ad6c3671b360d9b1b31b363666cd806cd8e63b1b60db46b61b8366c6ccd86cd8d6c6cc0d9c6e31b36363b1e06cd8d9b0e731b1b3370039ad85b896e2e49ad359b30ae6b614dad15b8a1b35a359a6b4d682b71ce8535b1b36619cdb0935a6c6b3961ad35a359ac15b35a369ad0a6b36635a71b4da0cb5b1acd6c140
  decide +kernel

theorem part_lrlrrlrrllrlrlrrr : start.l.r.l.r.r.l.r.r.l.l.r.l.r.l.r.r.r.ok := by
  apply Work.checked _ 0x1b34e668d6b46ccd9b035a73c0d9b363671e30736c0d6b496b5a49d2e91d2d9ac4b696cf1893696b920d9c6cc6d8d8d661b4e366c3c6e1b61b38e7806b358dad1ce36701ab4d9c731b636c1cb36369b0e76036cd1b8cd981b358b7269b3639c12d6c5accd99b09396b496b5b1239c66ccd856cd8d9b0d99b30a6e336c68b66c6c6d8d126ad5a4b5a5acd6240
  decide +kernel

theorem part_lrlrrlrrllrlrlrr : start.l.r.l.r.r.l.r.r.l.l.r.l.r.l.r.r.ok :=
  Work.join start.l.r.l.r.r.l.r.r.l.l.r.l.r.l.r.r (by decide +kernel) part_lrlrrlrrllrlrlrrl part_lrlrrlrrllrlrlrrr

theorem part_lrlrrlrrllrlrlr : start.l.r.l.r.r.l.r.r.l.l.r.l.r.l.r.ok :=
  Work.join start.l.r.l.r.r.l.r.r.l.l.r.l.r.l.r (by decide +kernel) part_lrlrrlrrllrlrlrl part_lrlrrlrrllrlrlrr

theorem part_lrlrrlrrllrlrl : start.l.r.l.r.r.l.r.r.l.l.r.l.r.l.ok :=
  Work.join start.l.r.l.r.r.l.r.r.l.l.r.l.r.l (by decide +kernel) part_lrlrrlrrllrlrll part_lrlrrlrrllrlrlr

theorem part_lrlrrlrrllrlrr : start.l.r.l.r.r.l.r.r.l.l.r.l.r.r.ok := by
  apply Work.checked _ 0x1cdc38e4da736686d876343669b272b94da8db16e29ad03671cc6c6d26cdb0db1b8366c6ce0d99b361b35c1cd606b3539569cae53580e666b3473636369356a0d6ccd1ae46c6cd589ccd35b436c356a4e5729b1aad484
  decide +kernel

theorem part_lrlrrlrrllrlr : start.l.r.l.r.r.l.r.r.l.l.r.l.r.ok :=
  Work.join start.l.r.l.r.r.l.r.r.l.l.r.l.r (by decide +kernel) part_lrlrrlrrllrlrl part_lrlrrlrrllrlrr

theorem part_lrlrrlrrllrl : start.l.r.l.r.r.l.r.r.l.l.r.l.ok :=
  Work.join start.l.r.l.r.r.l.r.r.l.l.r.l (by decide +kernel) part_lrlrrlrrllrll part_lrlrrlrrllrlr

theorem part_lrlrrlrrllrr : start.l.r.l.r.r.l.r.r.l.l.r.r.ok := by
  apply Work.checked _ 0x1cce4e9c6cc395acd1b4ccda6c6ce4d80e75a0d67638e7113b1d878763873a8ec3b0eb47668781b58d9a396d688d9b0d6a6cd6a1e60d99b1d8cd986b54d9a6b4d611ab53748763669b29aad990ec7601b34e64eccd98766c6cd8073a32e6535b361d9c1d38eb43ac1d9a3ad0ec3b1d836cd1cc73a03c71c7620e97266b49acb59a4b5b24d96d235a96b49ad40
  decide +kernel

theorem part_lrlrrlrrllr : start.l.r.l.r.r.l.r.r.l.l.r.ok :=
  Work.join start.l.r.l.r.r.l.r.r.l.l.r (by decide +kernel) part_lrlrrlrrllrl part_lrlrrlrrllrr

theorem part_lrlrrlrrll : start.l.r.l.r.r.l.r.r.l.l.ok :=
  Work.join start.l.r.l.r.r.l.r.r.l.l (by decide +kernel) part_lrlrrlrrlll part_lrlrrlrrllr

theorem part_lrlrrlrrlrl : start.l.r.l.r.r.l.r.r.l.r.l.ok := by
  apply Work.checked _ 0x1b6c38dc4e6e9d071d8f3838359b3660d6a5ad1ad366c33646d386b33669989cb4d99a368d6cd83666d31b36396c9a1b1cb90e5ad626cd90d99a6ccd1b35d06d3364d6c9b1b930db435a6cd81d68d5681b366c0
  decide +kernel

theorem part_lrlrrlrrlrrlll : start.l.r.l.r.r.l.r.r.l.r.r.l.l.l.ok := by
  apply Work.checked _ 0x1b5368d6a9b560
  decide +kernel

theorem part_lrlrrlrrlrrllrll : start.l.r.l.r.r.l.r.r.l.r.r.l.l.r.l.l.ok := by
  apply Work.checked _ 0x1b39b0d9b0d9b86d839726d0d6a6ad46cd8735366cc366d06b930e9b1d4f33981b8dc1bb0d5d6839d06b65a368d6ae46d0d99b381b34d4e669b26b63235a9ad9435a6b346b99cc399cc6c873539b4d0369b1b5a361e40
  decide +kernel

theorem part_lrlrrlrrlrrllrlrl : start.l.r.l.r.r.l.r.r.l.r.r.l.l.r.l.r.l.ok := by
  apply Work.checked _ 0x1b671b38366c69b38d9b039b1ce1b36366c1b3634dac6c6b68da03cce61ab99cc1d9c6cc356cd8da6c039c6e1b31ab9c6ce0738d8d6366c7361b36366c06ccd36b983599b671b380399cc5b496b4da36b1b433a71b3849cb4b99ce16d261ce3670ae5cc535ad1b61b35a36c1b916d3635ac6d0c8da5c96ce369c2e67384c0d9b1b361ce369c1b38d9b0e46cd8db0d9b0d69b46b58d6835b1b46b636c1b398873398e4e6731a366c6cd873398c6ce366c36906cd8d8d9b1b360d9b1b361cce70366c6d1b58da366d1b581b6370d9b0d69b46b58da0399a738d9c1b3366391b34d366c6d360d9b1b361b4e369b006ab69693572c8da5a5d38da6c2d926ab5ce17240
  decide +kernel

theorem part_lrlrrlrrlrrllrlrr : start.l.r.l.r.r.l.r.r.l.r.r.l.l.r.l.r.r.ok := by
  apply Work.checked _ 0x6d8d9b0db398733635cc0e6c76356839ada1b36366356b41b8e76035ad26b51b2e5c935a835a66a73398d35b1a1acd4d99aa1b38d98e66c6ce61b398d0d9a6cd8d9a0738da70e0
  decide +kernel

theorem part_lrlrrlrrlrrllrlr : start.l.r.l.r.r.l.r.r.l.r.r.l.l.r.l.r.ok :=
  Work.join start.l.r.l.r.r.l.r.r.l.r.r.l.l.r.l.r (by decide +kernel) part_lrlrrlrrlrrllrlrl part_lrlrrlrrlrrllrlrr

theorem part_lrlrrlrrlrrllrl : start.l.r.l.r.r.l.r.r.l.r.r.l.l.r.l.ok :=
  Work.join start.l.r.l.r.r.l.r.r.l.r.r.l.l.r.l (by decide +kernel) part_lrlrrlrrlrrllrll part_lrlrrlrrlrrllrlr

theorem part_lrlrrlrrlrrllrrl : start.l.r.l.r.r.l.r.r.l.r.r.l.l.r.r.l.ok := by
  apply Work.checked _ 0x1ad35a36c366d1b60da3666cd8356b46b61acd68dad071c8d9a6ce673186cd874d663cb1acd68369cd81b4e36a706cd8d69b06ad359ca359b360d6a73398e36586b4d9a835cc390
  decide +kernel

theorem part_lrlrrlrrlrrllrrr : start.l.r.l.r.r.l.r.r.l.r.r.l.l.r.r.r.ok := by
  apply Work.checked _ 0x6cad94e71ce1b26cd8cc35a9ab658359a6cc6cce6730e6731c86cd4d9ad303671b4e1d0d666b4b931acd6986ad4d6996ca356a6ad41b48dc6c6cc733926ce366c368c73363635a9ad1ad9368366c6d86cd8d6c1ce367086b34d367266359a9b3636635a306ada6c6d360d9b1b361b3988d5ad8db0d9b46d81b36370d9b0d6a6b46b58d680dcce61cce6364766c6d8d8371b1ac733481ab5cc5a35ab0da5a738d9c2da46ad696835b381cce70cb694da6c6d361b619ce3670c8d69726738d9c38cd9b14366c6cd86c9b398c9ad8da366c6d8399ce1369b1b4d86c46cd8cb694d9b1b361ad27339c38839c6d4da10
  decide +kernel

theorem part_lrlrrlrrlrrllrr : start.l.r.l.r.r.l.r.r.l.r.r.l.l.r.r.ok :=
  Work.join start.l.r.l.r.r.l.r.r.l.r.r.l.l.r.r (by decide +kernel) part_lrlrrlrrlrrllrrl part_lrlrrlrrlrrllrrr

theorem part_lrlrrlrrlrrllr : start.l.r.l.r.r.l.r.r.l.r.r.l.l.r.ok :=
  Work.join start.l.r.l.r.r.l.r.r.l.r.r.l.l.r (by decide +kernel) part_lrlrrlrrlrrllrl part_lrlrrlrrlrrllrr

theorem part_lrlrrlrrlrrll : start.l.r.l.r.r.l.r.r.l.r.r.l.l.ok :=
  Work.join start.l.r.l.r.r.l.r.r.l.r.r.l.l (by decide +kernel) part_lrlrrlrrlrrlll part_lrlrrlrrlrrllr

theorem part_lrlrrlrrlrrlrl : start.l.r.l.r.r.l.r.r.l.r.r.l.r.l.ok := by
  apply Work.checked _ 0x6b35c95ca36b4356a73369c2b5b146b56a0
  decide +kernel

theorem part_lrlrrlrrlrrlrr : start.l.r.l.r.r.l.r.r.l.r.r.l.r.r.ok := by
  apply Work.checked _ 0x6ccb5d26c6b6a360ed1ac796c8d686ce7074ec39e6730371bad01ae58d8d6cb46d8399b360355b4b6aa3636a6d51b60765a3b3636c6c0ea79b1b1b363700e71bb38d9b00d5d9c6cc1ae71b1b3606ecd0eb0397316d266ce366c3369c6d384c6b4ce96e4986ce3670b99cc4ce6c6c6cd8dc1c6d8d8db1b4318d5c99cb2e67384c03c7363639c6c3969ae41d9c6ce0dc6e1b1ce361b8e369365b300ecda370d9b1b606e35b36360e70d698d96ab546b646b4d5b28d9b40768ed0f1d839c7387639c0d5b8d8d9b06adc6c6cd81d4ea1b3335351cb2b5a536c71c996d38db1b0c8da5ab99c94355cb98a72ccb6c6d1ad8da1b446d4dcb2807666e23665b363660ee363661aad6a6c6da3600
  decide +kernel

theorem part_lrlrrlrrlrrlr : start.l.r.l.r.r.l.r.r.l.r.r.l.r.ok :=
  Work.join start.l.r.l.r.r.l.r.r.l.r.r.l.r (by decide +kernel) part_lrlrrlrrlrrlrl part_lrlrrlrrlrrlrr

theorem part_lrlrrlrrlrrl : start.l.r.l.r.r.l.r.r.l.r.r.l.ok :=
  Work.join start.l.r.l.r.r.l.r.r.l.r.r.l (by decide +kernel) part_lrlrrlrrlrrll part_lrlrrlrrlrrlr

theorem part_lrlrrlrrlrrr : start.l.r.l.r.r.l.r.r.l.r.r.r.ok := by
  apply Work.checked _ 0x1b8cd365a366c71b31b0d99a9b4d8d9b06d39b0d9b0d9ce1b360e6731b40db1ad6335a6b603ad3666cc1b334d9c6c6cc3669acd981cd5ac0e66b0d9b1b1b361a72d8b1acd5a8d9ac39a6cd46cd6836935a9b46ad68d6b06686cd3a66b0cd68da6b35616c1ce4d8d9371b386d87370dc0d69acd68359a6c9b2d4d5a366726b41ae43667269b34d9341ad0
  decide +kernel

theorem part_lrlrrlrrlrr : start.l.r.l.r.r.l.r.r.l.r.r.ok :=
  Work.join start.l.r.l.r.r.l.r.r.l.r.r (by decide +kernel) part_lrlrrlrrlrrl part_lrlrrlrrlrrr

theorem part_lrlrrlrrlr : start.l.r.l.r.r.l.r.r.l.r.ok :=
  Work.join start.l.r.l.r.r.l.r.r.l.r (by decide +kernel) part_lrlrrlrrlrl part_lrlrrlrrlrr

theorem part_lrlrrlrrl : start.l.r.l.r.r.l.r.r.l.ok :=
  Work.join start.l.r.l.r.r.l.r.r.l (by decide +kernel) part_lrlrrlrrll part_lrlrrlrrlr
