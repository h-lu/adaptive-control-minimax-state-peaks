module

public import PeakReview.Proofs.MixZ20.Part0008

/-! Mixed root zero, proposed leaf ranks 18530656 through 18553005. Every instruction is checked by kernel reduction. -/

@[expose] public section

namespace StatePeaks.Proof.Mesh.Fast.M0

set_option maxHeartbeats 40000000
set_option maxRecDepth 32768

theorem part_llrlllllll : start.l.l.r.l.l.l.l.l.l.l.ok := by
  apply Work.checked _ 0x6b4d4d8e9746cdc1ab46cd83574d4e0d6ad234e5d43b3174729b947666c6b34e668359a6b63583b36870f586b66874d9b0e0ea6c749ba41ad35a3366c63714e9a8d6a746b35c1b4cc7350d9ac6b3586e1b4d68e7073629ae6c4d46ad4d66cc369ad0d69b3586cd8366d1e1a36b631cb406ab54e568dac56d629ab46d8cae9507326e58d9b0d9a6ab4d6072e4e58d8ea6cd686cd3666d074e6c3a1e399874ea3a6360d5b52b5395a0ea4e9d40d56a9aad6478969b2b53665ca36a93346ab999359733239b512e4e6996e4c9b66d0e7132db5a86cd6a8c6686b358d569cab431ca720dab4b550
  decide +kernel

theorem part_llrllllllrll : start.l.l.r.l.l.l.l.l.l.r.l.l.ok := by
  apply Work.checked _ 0x6cd8d98d5a6c6cd835a6b436b4359ad35864d5b2d171ad9a28d969a6cccd968746b365ac2758b6b10e999a9b3474cd361b36336c63668e5c9b0d6c671ccc6b3581ad2d66c6cd81acd8d9a359a6b346acd60c6ad365a3969b2d0d9b4369b446cb936719b30d96cd35a0d66b1b34d6366870da6d19b886b4d8d98e971cb1b347334d835a6b9835969ad2d690d69ac6acd636686d36870d5b3347586cd86b359ac3303a3956a9ab46cd69ac2cd36ac59a36cd159d2b04d5a9ab5168ea5a99b26ad5a35ad18d8d3b45d298746acd4e9666a6ab09a3566ad466b5689b4d1d2e4d86ccd35a6d1b30cd6b344d669b34d619a35ac65ad628d59ccb471acd5a89b4e419a6ad353a566a9ab429ace96668ad6ac50
  decide +kernel

theorem part_llrllllllrlr : start.l.l.r.l.l.l.l.l.l.r.l.r.ok := by
  apply Work.checked _ 0x1b58ad4d68e59a35a6ccd6166d8a74ae51ab568ba4e9a0ad6b4d614d66b334575628d996a74b4d8b9991752752d0
  decide +kernel

theorem part_llrllllllrl : start.l.l.r.l.l.l.l.l.l.r.l.ok :=
  Work.join start.l.l.r.l.l.l.l.l.l.r.l (by decide +kernel) part_llrllllllrll part_llrllllllrlr

theorem part_llrllllllrrll : start.l.l.r.l.l.l.l.l.l.r.r.l.l.ok := by
  apply Work.checked _ 0x6eb9614d5bd432c6e2e58e968f4a6b3599ac1d46b356a3a361ae62ec660753a8ea7507a48
  decide +kernel

theorem part_llrllllllrrlr : start.l.l.r.l.l.l.l.l.l.r.r.l.r.ok := by
  apply Work.checked _ 0x1d399cb663a0ce8f327a4b935b370c5bb1886d963a369b1b31cd386b63a366368e66c36726c733807ca61f493a674b5ac71c3a0c39e4ea19e5d3a09f22772c3c977386391ab5a6d1a0fa43569ab51ace5728d9a72d1b334d99a0636cd6d38d1ad3972061cb365a72356b4d60d66ccd61c3d1d30f2975270d999b34d8d9c1accd64d671ace81b34d8d9a359ac6b46b3635a06b3359b1ac366b1acd60d672d0794b59a9b33635a0d6b31b3686ad681cb4d9c72723596b363668359a6b3635a1ad60f51d98e80372b74e89c83ad35a1759ad09b5a6b42dae4e5c846b4d68b69ad168b5c9cb916b4d68cf184d69ae45ad35a3345cb939722d6a6ad46e1b35a308756a0
  decide +kernel

theorem part_llrllllllrrl : start.l.l.r.l.l.l.l.l.l.r.r.l.ok :=
  Work.join start.l.l.r.l.l.l.l.l.l.r.r.l (by decide +kernel) part_llrllllllrrll part_llrllllllrrlr

theorem part_llrllllllrrr : start.l.l.r.l.l.l.l.l.l.r.r.r.ok := by
  apply Work.checked _ 0x6f589355f42cc6b58e3ca6b58746b58cc6ba581e90e9d1d3a136b36a5a84
  decide +kernel

theorem part_llrllllllrr : start.l.l.r.l.l.l.l.l.l.r.r.ok :=
  Work.join start.l.l.r.l.l.l.l.l.l.r.r (by decide +kernel) part_llrllllllrrl part_llrllllllrrr

theorem part_llrllllllr : start.l.l.r.l.l.l.l.l.l.r.ok :=
  Work.join start.l.l.r.l.l.l.l.l.l.r (by decide +kernel) part_llrllllllrl part_llrllllllrr

theorem part_llrllllll : start.l.l.r.l.l.l.l.l.l.ok :=
  Work.join start.l.l.r.l.l.l.l.l.l (by decide +kernel) part_llrlllllll part_llrllllllr

theorem part_llrlllllrll : start.l.l.r.l.l.l.l.l.r.l.l.ok := by
  apply Work.checked _ 0x1b55aa72ad50
  decide +kernel

theorem part_llrlllllrlrlllll : start.l.l.r.l.l.l.l.l.r.l.r.l.l.l.l.l.ok := by
  apply Work.checked _ 0x1ca
  decide +kernel

theorem part_llrlllllrlrllllrl : start.l.l.r.l.l.l.l.l.r.l.r.l.l.l.l.r.l.ok := by
  apply Work.checked _ 0x6ab95a8d56a9b6ad0e2b950c
  decide +kernel

theorem part_llrlllllrlrllllrrl : start.l.l.r.l.l.l.l.l.r.l.r.l.l.l.l.r.r.l.ok := by
  apply Work.checked _ 0x1ace65a35a74e8e9d0d4d0
  decide +kernel

theorem part_llrlllllrlrllllrrrl : start.l.l.r.l.l.l.l.l.r.l.r.l.l.l.l.r.r.r.l.ok := by
  apply Work.checked _ 0x6e334d354dce1cc6a7330d9b1b8726a73331ad366d0da63666369c69a8359ad1acd99a0d66ad1ab355a1ce839d464d66ad1ab4d666873a1b4d68c6a3d871e31e3c3c781cec398e71cc3674f21b61ceb47c673039b806cd34d3cc7661d69b0ed34d831bad0e9d837447a3a9d4375160e71c9a9b1d668eccd0ee4d8d61d6c9b472d073a0f3398799cc1d8eb0758eac30e9e47593b321d63ac38e406ad4f51c727a2c3999aa794eb0d8d98eac759a86c720d753ac3333546b3ab4755a1c69a74e8a81acd68d69d8ce436ab1ae7156a0e47334f19b0d9a69cdd983c39835b4c6b9ca60d9ab1acdd199a87536ac0da6d61c60
  decide +kernel

theorem part_llrlllllrlrllllrrrr : start.l.l.r.l.l.l.l.l.r.l.r.l.l.l.l.r.r.r.r.ok := by
  apply Work.checked _ 0x6ad3999a8d59a9e334d435ac6b358369ad618d4d6a6cd61c7389a366733631ad3674e89cc9b436669d3b0eb1d984d9e868e7281ab9568d666e8b4d39506d3750c6b59369ad0d6ad50e50
  decide +kernel

theorem part_llrlllllrlrllllrrr : start.l.l.r.l.l.l.l.l.r.l.r.l.l.l.l.r.r.r.ok :=
  Work.join start.l.l.r.l.l.l.l.l.r.l.r.l.l.l.l.r.r.r (by decide +kernel) part_llrlllllrlrllllrrrl part_llrlllllrlrllllrrrr

theorem part_llrlllllrlrllllrr : start.l.l.r.l.l.l.l.l.r.l.r.l.l.l.l.r.r.ok :=
  Work.join start.l.l.r.l.l.l.l.l.r.l.r.l.l.l.l.r.r (by decide +kernel) part_llrlllllrlrllllrrl part_llrlllllrlrllllrrr

theorem part_llrlllllrlrllllr : start.l.l.r.l.l.l.l.l.r.l.r.l.l.l.l.r.ok :=
  Work.join start.l.l.r.l.l.l.l.l.r.l.r.l.l.l.l.r (by decide +kernel) part_llrlllllrlrllllrl part_llrlllllrlrllllrr

theorem part_llrlllllrlrllll : start.l.l.r.l.l.l.l.l.r.l.r.l.l.l.l.ok :=
  Work.join start.l.l.r.l.l.l.l.l.r.l.r.l.l.l.l (by decide +kernel) part_llrlllllrlrlllll part_llrlllllrlrllllr

theorem part_llrlllllrlrlllrl : start.l.l.r.l.l.l.l.l.r.l.r.l.l.l.r.l.ok := by
  apply Work.checked _ 0x754d72b5432
  decide +kernel

theorem part_llrlllllrlrlllrrl : start.l.l.r.l.l.l.l.l.r.l.r.l.l.l.r.r.l.ok := by
  apply Work.checked _ 0x1b2ad535ab46d6856d6ad0a366573a2a76b49b50cd35b51d4eac1a60ea755a0
  decide +kernel

theorem part_llrlllllrlrlllrrrl : start.l.l.r.l.l.l.l.l.r.l.r.l.l.l.r.r.r.l.ok := by
  apply Work.checked _ 0x6d635ac32d4da69d3a3b1d983acd26e5a691e2371d4ec88739363c9dc61d98ecc1ae9d1789b135d3a339c4d688e9d611e39d0ec9d64681ab9d15a935753b22b9487558de2ad429af198d738cc3a9d60f450d6b1b369a1e86a74e8c9b8e6d18da3b631e61b69c35b93606ae9c7387389ce8bc46365ce39c39c70e9d19ce2343ad1d5a11d3a3a743b326d6691e20e6da1ad4d5b2346d91b8e35b66361aec6d0365ce39c39c6c39c738738c346b2e67387339c1cce70d9c1b0756a36ccd430e9d1d8ecc1af169b13574e8ce713588e9d6103565d93ac8b39d14c72b4bac9b64669d3b0b1a0d74eac32b951ab36ad46b9691ce8699d3ab0ca1e868d9ce34d86cceb1d6a1ba347306d68d6ad0753aad0a0
  decide +kernel

theorem part_llrlllllrlrlllrrrrllll : start.l.l.r.l.l.l.l.l.r.l.r.l.l.l.r.r.r.r.l.l.l.l.ok := by
  apply Work.checked _ 0x6b4d9c8d66ce7434b666472ad36753ab069a6cf0d20d9e0
  decide +kernel

theorem part_llrlllllrlrlllrrrrlllrl : start.l.l.r.l.l.l.l.l.r.l.r.l.l.l.r.r.r.r.l.l.l.r.l.ok := by
  apply Work.checked _ 0x1cccd39c72399a6cd0d569e663ccc3ac75a0d93653aad51d66a873a1c9a86ab53ac67568eb341b31b331e669aa3ccd4d60ec760e713940
  decide +kernel

theorem part_llrlllllrlrlllrrrrlllrr : start.l.l.r.l.l.l.l.l.r.l.r.l.l.l.r.r.r.r.l.l.l.r.r.ok := by
  apply Work.checked _ 0x1e70f0f1e0e75a1ce1b38365ac9b8736386ccc6b356364d474e8dd8d9c8d986ec6cd91b3680f3b0dc1e746e06e71a72c6c3738d365a35a0367669b4d0dcd39372681d3a3a9d56036b4d986d6c73307b1c731b9360f638f18e6c9b40eb1d981cf43ab1d59a0eb4756a1e01acb5939d0d9b473835a6e1a3566cb4738c6e330e99ba6cd91b36720db66c366cd901e71b8335ce34d968d6a1ae669ad1b34d96806cde7434f18e5b2686f4e1c79c31b3364e603a6755a8eab5406e71b1b34c37638d9b1c0f63b0ec70f1b27341ec71e347638e681d98ecc0eb476707659a6c3b2d394d581d5a8f2d30e9d400
  decide +kernel

theorem part_llrlllllrlrlllrrrrlllr : start.l.l.r.l.l.l.l.l.r.l.r.l.l.l.r.r.r.r.l.l.l.r.ok :=
  Work.join start.l.l.r.l.l.l.l.l.r.l.r.l.l.l.r.r.r.r.l.l.l.r (by decide +kernel) part_llrlllllrlrlllrrrrlllrl part_llrlllllrlrlllrrrrlllrr

theorem part_llrlllllrlrlllrrrrlll : start.l.l.r.l.l.l.l.l.r.l.r.l.l.l.r.r.r.r.l.l.l.ok :=
  Work.join start.l.l.r.l.l.l.l.l.r.l.r.l.l.l.r.r.r.r.l.l.l (by decide +kernel) part_llrlllllrlrlllrrrrllll part_llrlllllrlrlllrrrrlllr

theorem part_llrlllllrlrlllrrrrllr : start.l.l.r.l.l.l.l.l.r.l.r.l.l.l.r.r.r.r.l.l.r.ok := by
  apply Work.checked _ 0x7acd9b0d99b3606da6d0769ad0ec1b2d935b1ad835a738359ce1a1fb1d81e0ee99cc3b036ec763b0d9c0dcec761ce3e006dcce71a399b2d06b9c738d1ccd6803e9d870ec1ea741bd8ec3b18ec6721bb1d876387633b180dd693cb4c01d9a6d1b6383ad3583b34d61d8365a9b366366cc1b369b606ce6d0dc0fe0ceec766c06ebb007ce619b9c74c36b39807ce39867b361d98766c383d8ec3b1c03d4cf4a79400f8cd354f58e8761bad31d9a68361ccd90ec669b3347ac67668ecd03b383b180ee32e54f4e871ba9d90d1ad0ec65b3327a6753a83b0e41e9d40
  decide +kernel

theorem part_llrlllllrlrlllrrrrll : start.l.l.r.l.l.l.l.l.r.l.r.l.l.l.r.r.r.r.l.l.ok :=
  Work.join start.l.l.r.l.l.l.l.l.r.l.r.l.l.l.r.r.r.r.l.l (by decide +kernel) part_llrlllllrlrlllrrrrlll part_llrlllllrlrlllrrrrllr

theorem part_llrlllllrlrlllrrrrlr : start.l.l.r.l.l.l.l.l.r.l.r.l.l.l.r.r.r.r.l.r.ok := by
  apply Work.checked _ 0x75a6cd83b360ecd870eb1c730eb35875a1d8e1ce398366c6cd61d3a1ce26a6cda339351ab4d5a35b1b360d69b835a73868d6b1b35a1ce1b8e1b3341acd663569ac3a760e7136535b1b3619ce26a359a9b36359b306b4da6d81ace9d8346b3568d66b0da6b4366b1b8366b1b87203b196a74cb586b3655aa35a6b32d950356a6ad4754ead41a366cda1b86e31b368dc366394765b23b43b18ecd86d87306cd6c6b60db60e6e1a35a6b46cd86d31b3343ab54761d8e1b5b1b358373836c606e2d2e5369b61726a6d368d34366c5c9a738a6b6366b0cdc636668d69ad469a81ab5395a8d996a9ccd3990dac6b5681d58d5cad43750d0
  decide +kernel

theorem part_llrlllllrlrlllrrrrl : start.l.l.r.l.l.l.l.l.r.l.r.l.l.l.r.r.r.r.l.ok :=
  Work.join start.l.l.r.l.l.l.l.l.r.l.r.l.l.l.r.r.r.r.l (by decide +kernel) part_llrlllllrlrlllrrrrll part_llrlllllrlrlllrrrrlr

theorem part_llrlllllrlrlllrrrrrll : start.l.l.r.l.l.l.l.l.r.l.r.l.l.l.r.r.r.r.r.l.l.ok := by
  apply Work.checked _ 0x6b35a3673135a5a6a738cc6cecc76660f8cf187b1e1d8c1d98ecc0d9d5a3ab41bad0c39e87663ccd83a741ce9d0e41ad933718e5366b1a68e74766c70db39a3607761c6e383b8ec70db03acd1d6a6c06ceccd47669ac0eb47473a07a3b43b3358799b1b341d3b036758eb074eb0c03569a7563ad23a7439353746661b2b94d63a9d46c755a3aad426cb1d58ecad438e9d13940da6b26d5a8d6cccb95070
  decide +kernel

theorem part_llrlllllrlrlllrrrrrlr : start.l.l.r.l.l.l.l.l.r.l.r.l.l.l.r.r.r.r.r.l.r.ok := by
  apply Work.checked _ 0x6dad8d9b06cdc1b8d1b4e9b436636646fb0e760ec763c07d873b0763b1d8036ec71d8c6b64d837638ec639a7300f99e30f8ce76181bab4756a0367b1cc78d983d8f1c3b1b301e63cc3b2d3535a1b65b26a738b501b3cccd987c666cd03674ea01b66b1b3660d9ce0dce1c35a6d35a1b4d86ce30fb1d8ec3b1d80f3b1d8077638e63b1c6c1bb1c7301f8e760e1e9d8703d94ea06cf63b1c3b1b307b1d8ec1d8d980f8c66d96a6b1ce34d9436b4d8e71a6cb00d9ec71a73343d8f0f18e6681b3ab1d5a00356ad1ead51e666a0e393a6755a3aad41b27286ad966a3ea63d30e707646eb3354799aa1c3680da6ab3d3ac197c348d95a9e9d0e34dd3a1a41b6a0
  decide +kernel

theorem part_llrlllllrlrlllrrrrrl : start.l.l.r.l.l.l.l.l.r.l.r.l.l.l.r.r.r.r.r.l.ok :=
  Work.join start.l.l.r.l.l.l.l.l.r.l.r.l.l.l.r.r.r.r.r.l (by decide +kernel) part_llrlllllrlrlllrrrrrll part_llrlllllrlrlllrrrrrlr

theorem part_llrlllllrlrlllrrrrrr : start.l.l.r.l.l.l.l.l.r.l.r.l.l.l.r.r.r.r.r.r.ok := by
  apply Work.checked _ 0x1d68ec3b18f361c723ad1d874c3ad1d8769b43b07633b1875a3a39839b1c699cb26d8d6b0e6d0d98d99a369b471a6a1b4d68dc364d4e71698d9a9b351b4d6c1b4e1b4e346d8d6b0dc393940e56a729cb92d46d68d5cab40ea6b51b86366c69a9cccc768f0e63c6686ce70d8d9371c69a8eb51d878c768d8e606ab4dc599ca3956a7368b4d371981ab356a3569ab543a76073a8c8
  decide +kernel

theorem part_llrlllllrlrlllrrrrr : start.l.l.r.l.l.l.l.l.r.l.r.l.l.l.r.r.r.r.r.ok :=
  Work.join start.l.l.r.l.l.l.l.l.r.l.r.l.l.l.r.r.r.r.r (by decide +kernel) part_llrlllllrlrlllrrrrrl part_llrlllllrlrlllrrrrrr

theorem part_llrlllllrlrlllrrrr : start.l.l.r.l.l.l.l.l.r.l.r.l.l.l.r.r.r.r.ok :=
  Work.join start.l.l.r.l.l.l.l.l.r.l.r.l.l.l.r.r.r.r (by decide +kernel) part_llrlllllrlrlllrrrrl part_llrlllllrlrlllrrrrr

theorem part_llrlllllrlrlllrrr : start.l.l.r.l.l.l.l.l.r.l.r.l.l.l.r.r.r.ok :=
  Work.join start.l.l.r.l.l.l.l.l.r.l.r.l.l.l.r.r.r (by decide +kernel) part_llrlllllrlrlllrrrl part_llrlllllrlrlllrrrr

theorem part_llrlllllrlrlllrr : start.l.l.r.l.l.l.l.l.r.l.r.l.l.l.r.r.ok :=
  Work.join start.l.l.r.l.l.l.l.l.r.l.r.l.l.l.r.r (by decide +kernel) part_llrlllllrlrlllrrl part_llrlllllrlrlllrrr

theorem part_llrlllllrlrlllr : start.l.l.r.l.l.l.l.l.r.l.r.l.l.l.r.ok :=
  Work.join start.l.l.r.l.l.l.l.l.r.l.r.l.l.l.r (by decide +kernel) part_llrlllllrlrlllrl part_llrlllllrlrlllrr

theorem part_llrlllllrlrlll : start.l.l.r.l.l.l.l.l.r.l.r.l.l.l.ok :=
  Work.join start.l.l.r.l.l.l.l.l.r.l.r.l.l.l (by decide +kernel) part_llrlllllrlrllll part_llrlllllrlrlllr

theorem part_llrlllllrlrllrl : start.l.l.r.l.l.l.l.l.r.l.r.l.l.r.l.ok := by
  apply Work.checked _ 0x6ab54d6b1b35686725b368b48e7156a9acd568d66ccd335439d0e744b69ad61690e743c4e95d6a7512d14
  decide +kernel

theorem part_llrlllllrlrllrrll : start.l.l.r.l.l.l.l.l.r.l.r.l.l.r.r.l.l.ok := by
  apply Work.checked _ 0x6ae662
  decide +kernel

theorem part_llrlllllrlrllrrlrl : start.l.l.r.l.l.l.l.l.r.l.r.l.l.r.r.l.r.l.ok := by
  apply Work.checked _ 0x1eae53a265d4ad9c69b363986cf21d23e5388f4a47944f28b5d4a65ab9c8d3366c6e386ce399b81e3874ad67468e5738d03a57334d9c730dc3a43d2ba7468e573231d0f1c5cae63586e70ec34dc6b1cc738d9c1ce398d9b3806bc8b35b1b386cd9b0731cad9c68e5738c06b938b71d1d31ce36c741ce3939b381ae94f283d2b9d1a3573220dc71e49b363ce31e40e95d5d327a513a31f2507d4a56ae666ce46c63d28e91e511d7a9d44a7448
  decide +kernel

theorem part_llrlllllrlrllrrlrr : start.l.l.r.l.l.l.l.l.r.l.r.l.l.r.r.l.r.r.ok := by
  apply Work.checked _ 0x1aba663a8cd72d31eb513a34e9d45ad3a669ad3a360f41e9ad447d1306b90eb54d74a23c98d6e27469cce9e0e57388dc987713335ad8c79c47486b53a1ad8b4e366c7478da31b4b43574c732db1a19b3366c39c6b1ad31ce370d6c6b40daba6681d3a8b56cc74cd371c74c1e81aead9863e887338e71e0d6c6ae60d69c6cda760f306b58d66d1b1d38d980d5d34732db1a19accd8da66c39c6e1ad3a1b36371ad035b26ad69d1a035a6b45ad8da7469ad8e60eb506b5a9aba668603a66dcba627a43a06ae998e8b599ba33d23587a9d44cd3a7516ccd668e669b8e3a60e9d07a9d447d121d3a0752ba6afa8998743d320
  decide +kernel

theorem part_llrlllllrlrllrrlr : start.l.l.r.l.l.l.l.l.r.l.r.l.l.r.r.l.r.ok :=
  Work.join start.l.l.r.l.l.l.l.l.r.l.r.l.l.r.r.l.r (by decide +kernel) part_llrlllllrlrllrrlrl part_llrlllllrlrllrrlrr

theorem part_llrlllllrlrllrrl : start.l.l.r.l.l.l.l.l.r.l.r.l.l.r.r.l.ok :=
  Work.join start.l.l.r.l.l.l.l.l.r.l.r.l.l.r.r.l (by decide +kernel) part_llrlllllrlrllrrll part_llrlllllrlrllrrlr

theorem part_llrlllllrlrllrrr : start.l.l.r.l.l.l.l.l.r.l.r.l.l.r.r.r.ok := by
  apply Work.checked _ 0x738ab9c54d956a9b9d0cd369b1c91b2ad953d8da1c69ad39c364d07558eab41cea896ad39996a8d569cd8ce4cd643a74371239c56ae94e2738a9b332e7164ed361d8726b4e9d8366350d665ce2d2759b0ec3935a6d8dac1b386c8378ab546e7156a83ab51d5a8635355aa6cd68dc364d4dc66986e2ad5359b31ce8738c729b368dc39350758eab0753aad0c60eb1d5a0e7544
  decide +kernel

theorem part_llrlllllrlrllrr : start.l.l.r.l.l.l.l.l.r.l.r.l.l.r.r.ok :=
  Work.join start.l.l.r.l.l.l.l.l.r.l.r.l.l.r.r (by decide +kernel) part_llrlllllrlrllrrl part_llrlllllrlrllrrr

theorem part_llrlllllrlrllr : start.l.l.r.l.l.l.l.l.r.l.r.l.l.r.ok :=
  Work.join start.l.l.r.l.l.l.l.l.r.l.r.l.l.r (by decide +kernel) part_llrlllllrlrllrl part_llrlllllrlrllrr

theorem part_llrlllllrlrll : start.l.l.r.l.l.l.l.l.r.l.r.l.l.ok :=
  Work.join start.l.l.r.l.l.l.l.l.r.l.r.l.l (by decide +kernel) part_llrlllllrlrlll part_llrlllllrlrllr

theorem part_llrlllllrlrlrll : start.l.l.r.l.l.l.l.l.r.l.r.l.r.l.l.ok := by
  apply Work.checked _ 0x1acd9a39d0e4ba5935ab4719a359ac6b35a1b4d6c1b631a6cd68ce49acda6359ac6e4d360d6b50e4ea71a0d5ac6ad683692
  decide +kernel

theorem part_llrlllllrlrlrlrl : start.l.l.r.l.l.l.l.l.r.l.r.l.r.l.r.l.ok := by
  apply Work.checked _ 0x1ca
  decide +kernel

theorem part_llrlllllrlrlrlrrl : start.l.l.r.l.l.l.l.l.r.l.r.l.r.l.r.r.l.ok := by
  apply Work.checked _ 0x6d5355a9b2b50c
  decide +kernel

theorem part_llrlllllrlrlrlrrrl : start.l.l.r.l.l.l.l.l.r.l.r.l.r.l.r.r.r.l.ok := by
  apply Work.checked _ 0x74e8ad359ce4d1acde8753a89b073a86a74e8c8e9d615a6b37474e8764ec89b436674e8e9d83ac9d6468e73a883ab26e5690e9d4536c6b661e860
  decide +kernel

theorem part_llrlllllrlrlrlrrrrll : start.l.l.r.l.l.l.l.l.r.l.r.l.r.l.r.r.r.r.l.l.ok := by
  apply Work.checked _ 0x6d66cc6c368dcd8c6c3ec3c3707d87b07c3e01b99b1b3436e718f23c66c079723ce3983a9d681f1c3b8f03b34d1b969ac0f29e6686c0e71ce3670e70dc4d66b1b1a1fb0f60f1ce07d86ec1f0f1c039b9b2731b64d0dd8d398d6c9b00f99cc3ccf181ceb1d5a039f1b1b83d8e636c07a3ad34d8765a69ad01f334799b20e780355a9d58eab5438d375146b2d5367568ead41a6a753aa3a750e4d40d66cae51ad3ce1972870da69cc793ce0ec7560dd618e6c6c86cd8e7199a3e63cc1ea3b1d607ac7560e478e70f1a06b395a3569ba32cd5075356ad08
  decide +kernel

theorem part_llrlllllrlrlrlrrrrlr : start.l.l.r.l.l.l.l.l.r.l.r.l.r.l.r.r.r.r.l.r.ok := by
  apply Work.checked _ 0x770e34e6639c6c3b361e1c9dc3346e70d8355a9cd8e34d39661b8ccb54d9b61ce1a6a738cd340d66a6ad354763ac0dd464d96a6cd1cd34d4e67306b355a35672ad41b35ac3c1a8
  decide +kernel

theorem part_llrlllllrlrlrlrrrrl : start.l.l.r.l.l.l.l.l.r.l.r.l.r.l.r.r.r.r.l.ok :=
  Work.join start.l.l.r.l.l.l.l.l.r.l.r.l.r.l.r.r.r.r.l (by decide +kernel) part_llrlllllrlrlrlrrrrll part_llrlllllrlrlrlrrrrlr

theorem part_llrlllllrlrlrlrrrrr : start.l.l.r.l.l.l.l.l.r.l.r.l.r.l.r.r.r.r.r.ok := by
  apply Work.checked _ 0x1ab4cf199cc9b343566ab51ab4d9999aa0e6d1e0d4d666ad361ad635ab06e31a3b19a72c6ceb1d683663674e86c86db18d8ec98ea799c1d9a6a3b34d9a06cd86f30eb1d60d981ae568d5a6e8ae506d72b426ad39a68e669b374364da0dad4390
  decide +kernel

theorem part_llrlllllrlrlrlrrrr : start.l.l.r.l.l.l.l.l.r.l.r.l.r.l.r.r.r.r.ok :=
  Work.join start.l.l.r.l.l.l.l.l.r.l.r.l.r.l.r.r.r.r (by decide +kernel) part_llrlllllrlrlrlrrrrl part_llrlllllrlrlrlrrrrr

theorem part_llrlllllrlrlrlrrr : start.l.l.r.l.l.l.l.l.r.l.r.l.r.l.r.r.r.ok :=
  Work.join start.l.l.r.l.l.l.l.l.r.l.r.l.r.l.r.r.r (by decide +kernel) part_llrlllllrlrlrlrrrl part_llrlllllrlrlrlrrrr

theorem part_llrlllllrlrlrlrr : start.l.l.r.l.l.l.l.l.r.l.r.l.r.l.r.r.ok :=
  Work.join start.l.l.r.l.l.l.l.l.r.l.r.l.r.l.r.r (by decide +kernel) part_llrlllllrlrlrlrrl part_llrlllllrlrlrlrrr

theorem part_llrlllllrlrlrlr : start.l.l.r.l.l.l.l.l.r.l.r.l.r.l.r.ok :=
  Work.join start.l.l.r.l.l.l.l.l.r.l.r.l.r.l.r (by decide +kernel) part_llrlllllrlrlrlrl part_llrlllllrlrlrlrr

theorem part_llrlllllrlrlrl : start.l.l.r.l.l.l.l.l.r.l.r.l.r.l.ok :=
  Work.join start.l.l.r.l.l.l.l.l.r.l.r.l.r.l (by decide +kernel) part_llrlllllrlrlrll part_llrlllllrlrlrlr

theorem part_llrlllllrlrlrr : start.l.l.r.l.l.l.l.l.r.l.r.l.r.r.ok := by
  apply Work.checked _ 0x1aad53566ad46ad355aa1d3a1a5b58d9ac3348d56a9aad4dc65aa355aa6dc32d99a43b1d60e4b59ab46b355a8738690e7434e95d2ba6ba513a347e94a51355a6d368b2dc546ab4da6b619a5ce2a1e1a4
  decide +kernel

theorem part_llrlllllrlrlr : start.l.l.r.l.l.l.l.l.r.l.r.l.r.ok :=
  Work.join start.l.l.r.l.l.l.l.l.r.l.r.l.r (by decide +kernel) part_llrlllllrlrlrl part_llrlllllrlrlrr

theorem part_llrlllllrlrl : start.l.l.r.l.l.l.l.l.r.l.r.l.ok :=
  Work.join start.l.l.r.l.l.l.l.l.r.l.r.l (by decide +kernel) part_llrlllllrlrll part_llrlllllrlrlr

theorem part_llrlllllrlrrll : start.l.l.r.l.l.l.l.l.r.l.r.r.l.l.ok := by
  apply Work.checked _ 0x1d33ad1d0b5a6364f38d34f1c72472ba876313574b2399a758e8e98761b58e86b399a3a369c1b2d1bb871a733478ce61d9b0f0f18dc69a8e71e387339035a6ad1b569ad303b26b33668d6669ccd3506ad3599ad40dce867388db26b561b366935acc1b5336a41aba97274b4439748
  decide +kernel

theorem part_llrlllllrlrrlr : start.l.l.r.l.l.l.l.l.r.l.r.r.l.r.ok := by
  apply Work.checked _ 0x7d68ed219a6d63ab51b56a0d2795a72a370e4f2b53966c8e65ac9ccd399a06cf0721ea750e3d18d69ab46d5aa36ad506c68f32b994761c9f196cc9ce34f1c6876333664ecd8761d303d68da83c6036b46cd5a83747467d21b1d3a3568d8dab6668b66b8c435c1ad0e96676966b4cd0d5cb0d3586ad35a8d5a9ab50dac6d5a0d2d9ac6b3586d368731356a6ad3568d569acb506cdc1a6cb5a635b1b358366cc34356a9ccb991ab54f1976321b568daad0738c5ab4d568d569acb50db1b60e7189cccd39c69a3965a9b334d646d8cd2d64db86c69ccd340d5ac74dab40d4d969ad1cccd4e669b306b358d59aad06cd9ac39b41a81b355aa6ab541d4e666b744e8d83a0
  decide +kernel

theorem part_llrlllllrlrrl : start.l.l.r.l.l.l.l.l.r.l.r.r.l.ok :=
  Work.join start.l.l.r.l.l.l.l.l.r.l.r.r.l (by decide +kernel) part_llrlllllrlrrll part_llrlllllrlrrlr

theorem part_llrlllllrlrrr : start.l.l.r.l.l.l.l.l.r.l.r.r.r.ok := by
  apply Work.checked _ 0x1cd69d3a0cb99b39b064ece5d2748e19cad9cb4e96c870c3a56d929ae62d34d69d33919a720e36ac5369c6d6196ce368c9b35a3336b1ad356870cdac716d35b0e11b52ba535a72d1c69a6b58e34871d28
  decide +kernel

theorem part_llrlllllrlrr : start.l.l.r.l.l.l.l.l.r.l.r.r.ok :=
  Work.join start.l.l.r.l.l.l.l.l.r.l.r.r (by decide +kernel) part_llrlllllrlrrl part_llrlllllrlrrr

theorem part_llrlllllrlr : start.l.l.r.l.l.l.l.l.r.l.r.ok :=
  Work.join start.l.l.r.l.l.l.l.l.r.l.r (by decide +kernel) part_llrlllllrlrl part_llrlllllrlrr

theorem part_llrlllllrl : start.l.l.r.l.l.l.l.l.r.l.ok :=
  Work.join start.l.l.r.l.l.l.l.l.r.l (by decide +kernel) part_llrlllllrll part_llrlllllrlr

theorem part_llrlllllrrllll : start.l.l.r.l.l.l.l.l.r.r.l.l.l.l.ok := by
  apply Work.checked _ 0x1b4b4e58d6395a6ad0d9ac6726d62d1ac6d2cd4e56836b0d65ad1ad2d66a1366c5ad31cb4d8d35a6b41d1ad3596b08d66c6b4d872b4d63666ca6d41c6b358d69ab427334d666cc336b44366b19b4c6cd63391ad339369686b4d3364d6c73869b30da5b26cd8cda41acd8d59b0d66c6b3606ce36a6d0c72cd63668d69ad1acd60d6b1b360d1ad6334d68d66c35b19a72c6d2d351ad633935a0d9b31b3660d99ad35a135a6b1ab358d9a1d3a1a1b4ad4e568e9d17273a29cd3650d6c6726b52d1ac75a3b0d8ce9d198e746c5cec2c0d99ad35a0d66a72b3586cd8cd95a9cad0635a6b46b3a1cb4d8d399729cb41ad69a86b358d696acd420d9acc6cd660e4e56a6ad1b6632cec54d6b5859d2864
  decide +kernel

theorem part_llrlllllrrlllrl : start.l.l.r.l.l.l.l.l.r.r.l.l.l.r.l.ok := by
  apply Work.checked _ 0x6e2b94db45728d9969b6632d1ad368b4db1b5a1683c2
  decide +kernel

theorem part_llrlllllrrlllrrl : start.l.l.r.l.l.l.l.l.r.r.l.l.l.r.r.l.ok := by
  apply Work.checked _ 0x1d2
  decide +kernel

theorem part_llrlllllrrlllrrrl : start.l.l.r.l.l.l.l.l.r.r.l.l.l.r.r.r.l.ok := by
  apply Work.checked _ 0x76368b396366b1b3617389b4da2d0d9c59a9ad8db0b5369b160
  decide +kernel

theorem part_llrlllllrrlllrrrrl : start.l.l.r.l.l.l.l.l.r.r.l.l.l.r.r.r.r.l.ok := by
  apply Work.checked _ 0x6ad4d69ad1ad35a1ad358d69ad034d9ab4d68d5a6ad06365a6b4b46cb46b4d668d686ad356355a6ac359ac6acd606cd8c6d4d36a68d69ad1acd68390e71ce1e70ce98766c3b2706cd61b3635a3a6c31acd4d696728d74e1a6b31d8ec2d939c583666a6cd1e9c4e8d9b1a6cb03666d35a0d66b1ab4d95a1acd8e66cad060
  decide +kernel

theorem part_llrlllllrrlllrrrrr : start.l.l.r.l.l.l.l.l.r.r.l.l.l.r.r.r.r.r.ok := by
  apply Work.checked _ 0x6b3968d66b0d69b1b2ce5835b26c6cb3561b4e359b039b30d96b51ad366c1366c6726d8b46b46cd8b394da59a86d2e4d9b19b48d66c35966cb1b362cd941b5a6c1ad2d5a8d5a99ab358235a6b4ad46d8ec363a713b361d9ac1c763ac21b34d668f31b1e70d8733906b46ad365a6cb0d66b1ad35a09b4ad395a3b1d698674ec26e8b6435a56a6d2b51ce34d8d94e9d85c73a2836c35a72cd1acd36569cac10
  decide +kernel

theorem part_llrlllllrrlllrrrr : start.l.l.r.l.l.l.l.l.r.r.l.l.l.r.r.r.r.ok :=
  Work.join start.l.l.r.l.l.l.l.l.r.r.l.l.l.r.r.r.r (by decide +kernel) part_llrlllllrrlllrrrrl part_llrlllllrrlllrrrrr

theorem part_llrlllllrrlllrrr : start.l.l.r.l.l.l.l.l.r.r.l.l.l.r.r.r.ok :=
  Work.join start.l.l.r.l.l.l.l.l.r.r.l.l.l.r.r.r (by decide +kernel) part_llrlllllrrlllrrrl part_llrlllllrrlllrrrr

theorem part_llrlllllrrlllrr : start.l.l.r.l.l.l.l.l.r.r.l.l.l.r.r.ok :=
  Work.join start.l.l.r.l.l.l.l.l.r.r.l.l.l.r.r (by decide +kernel) part_llrlllllrrlllrrl part_llrlllllrrlllrrr

theorem part_llrlllllrrlllr : start.l.l.r.l.l.l.l.l.r.r.l.l.l.r.ok :=
  Work.join start.l.l.r.l.l.l.l.l.r.r.l.l.l.r (by decide +kernel) part_llrlllllrrlllrl part_llrlllllrrlllrr

theorem part_llrlllllrrlll : start.l.l.r.l.l.l.l.l.r.r.l.l.l.ok :=
  Work.join start.l.l.r.l.l.l.l.l.r.r.l.l.l (by decide +kernel) part_llrlllllrrllll part_llrlllllrrlllr

theorem part_llrlllllrrllrll : start.l.l.r.l.l.l.l.l.r.r.l.l.r.l.l.ok := by
  apply Work.checked _ 0x1aad5356a39572a6d8abb150b4
  decide +kernel

theorem part_llrlllllrrllrlrl : start.l.l.r.l.l.l.l.l.r.r.l.l.r.l.r.l.ok := by
  apply Work.checked _ 0x6ab53a74569aa355a9d368ad35682
  decide +kernel

theorem part_llrlllllrrllrlrrl : start.l.l.r.l.l.l.l.l.r.r.l.l.r.l.r.r.l.ok := by
  apply Work.checked _ 0x1c
  decide +kernel

theorem part_llrlllllrrllrlrrrll : start.l.l.r.l.l.l.l.l.r.r.l.l.r.l.r.r.r.l.l.ok := by
  apply Work.checked _ 0x6cd70e39359ad871b48d9b169b363390d6c726c729ccd98d9c35ac369986cd8cd9399ac71b48359a6ac6cb353659a1acd3568d66a6cb340da5ad46b4b690d6a6b46ad58d5a86b35a35a6ad070d9ad1c726b58cd1ad8ce4e9686ccd9b0d9b0d6b0db19c366cd1b361b46d8cc359ac71ad31b358e36906acd8d59b0d66c6acd81ad2d5a8d5a96b486b34d68d5a6ac6b35835ac6b5830
  decide +kernel

theorem part_llrlllllrrllrlrrrlr : start.l.l.r.l.l.l.l.l.r.r.l.l.r.l.r.r.r.l.r.ok := by
  apply Work.checked _ 0x6cd8d335366ce1ce1b61cb0d9ac6726b396c38da4366c5ccc6b1b38d9b0e3671cc36c5a1b398e70d8d9399b361b361b3586d33035ad4da0d69ab46b34d6686acd5a359a6cb35073835a9ad46b535aa19b5a36b508d9ac7387474cc6b638e3961b35a38da6366b19c86cd8d9b0ec3671ce0d9b19b0d69b361c6ce31ad8cd8366c6cd86cd86cd61ad8ce1b366c366c36b0db1981ad2d5a9ab506ad35a3569ab43569ad1ab4d5a0e781ab356356b0d669cb346acd5a0cdac6d610
  decide +kernel

theorem part_llrlllllrrllrlrrrl : start.l.l.r.l.l.l.l.l.r.r.l.l.r.l.r.r.r.l.ok :=
  Work.join start.l.l.r.l.l.l.l.l.r.r.l.l.r.l.r.r.r.l (by decide +kernel) part_llrlllllrrllrlrrrll part_llrlllllrrllrlrrrlr

theorem part_llrlllllrrllrlrrrr : start.l.l.r.l.l.l.l.l.r.r.l.l.r.l.r.r.r.r.ok := by
  apply Work.checked _ 0x6d8cd36968da5a72c35b199a9ad8ccd46cd6339366b19c835a6b3586b4d59ac0db0d69b1ad4d6864e59ac6b3586d8ccd4e666a36c669cb41ad35a35a6b341b586b3635a6b43236966a72cd472cd4d5a1b358cd35ac672359b0d6c669ac6d8ccd606d86ad4d68d696ad426ad35a3566b0db19a72d1ac72cd4d5a0ec359b1ad2d5a10
  decide +kernel

theorem part_llrlllllrrllrlrrr : start.l.l.r.l.l.l.l.l.r.r.l.l.r.l.r.r.r.ok :=
  Work.join start.l.l.r.l.l.l.l.l.r.r.l.l.r.l.r.r.r (by decide +kernel) part_llrlllllrrllrlrrrl part_llrlllllrrllrlrrrr

theorem part_llrlllllrrllrlrr : start.l.l.r.l.l.l.l.l.r.r.l.l.r.l.r.r.ok :=
  Work.join start.l.l.r.l.l.l.l.l.r.r.l.l.r.l.r.r (by decide +kernel) part_llrlllllrrllrlrrl part_llrlllllrrllrlrrr

theorem part_llrlllllrrllrlr : start.l.l.r.l.l.l.l.l.r.r.l.l.r.l.r.ok :=
  Work.join start.l.l.r.l.l.l.l.l.r.r.l.l.r.l.r (by decide +kernel) part_llrlllllrrllrlrl part_llrlllllrrllrlrr

theorem part_llrlllllrrllrl : start.l.l.r.l.l.l.l.l.r.r.l.l.r.l.ok :=
  Work.join start.l.l.r.l.l.l.l.l.r.r.l.l.r.l (by decide +kernel) part_llrlllllrrllrll part_llrlllllrrllrlr

theorem part_llrlllllrrllrrl : start.l.l.r.l.l.l.l.l.r.r.l.l.r.r.l.ok := by
  apply Work.checked _ 0x1ab5395a8d572a6cb369960b4
  decide +kernel
