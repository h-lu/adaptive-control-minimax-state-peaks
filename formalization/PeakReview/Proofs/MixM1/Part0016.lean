module

public import PeakReview.Proofs.MixM1.Part0015

/-! Mixed root 1, leaves 312980 through 332799 of the proposed subdivision.
The unsigned trace checks both children even if an earlier guard could have closed their parent. -/

@[expose] public section

namespace StatePeaks.Proof.Mesh.Fast.M1

set_option maxHeartbeats 40000000
set_option maxRecDepth 32768

theorem part_llrlrllrllrlllllrrllrlr : start.l.l.r.l.r.l.l.r.l.l.r.l.l.l.l.l.r.r.l.l.r.l.r.ok := by
  apply Work.checked _ 0x7ccdcc0dd9ac0f3c1cbce076c365d80fb1e07b33981f1c3ae63983b38738dd3c00f499b1b99d384e8f4986d36365d268da9b1d3a335a7361365d203c71cce741ae6398eccd99a073363d0ea5d8e35a81b363a3a6cd8d9b07a0ee1766733441d9e1ae0e65d366c6cc6e36366c039e1d99cd81b3371b0b96ccd366c7300d9b1cbb1c1ab639b8783ab99a06b4d3d0e9738d98d9b360ea01b34e97a271b06b6353acd9a1e1e30dc79b1b983ada0eb6860e959a6b4e66cc2ea93a53a9560366b1cd39687474bb36c23b2dc435e91c399cc7a1d4bcc761d41b6745b4db0875c2eb366688f52ea40d6cc1cce786c36763b60dc0d99a6d34d983966cd46cccf466c1b540
  decide +kernel

theorem part_llrlrllrllrlllllrrllrl : start.l.l.r.l.r.l.l.r.l.l.r.l.l.l.l.l.r.r.l.l.r.l.ok :=
  Work.join start.l.l.r.l.r.l.l.r.l.l.r.l.l.l.l.l.r.r.l.l.r.l (by decide +kernel) part_llrlrllrllrlllllrrllrll part_llrlrllrllrlllllrrllrlr

theorem part_llrlrllrllrlllllrrllrr : start.l.l.r.l.r.l.l.r.l.l.r.l.l.l.l.l.r.r.l.l.r.r.ok := by
  apply Work.checked _ 0x1b3366d0b5b175b09cbc874c6ce2dce18d9ac5d6d10d6975a89ac1d0d99b345d8e372d931d823b1c78f0d874f0ee1db073c06cd34e5c9b1b4c1b8e34d5c9ca39c6e1b276b0cd836a86cd98d9b360d6ac369ad510d99e93345d3374ba4c7426b58b5d311ccd8d9749a3b87a1cc738cd71365c83a8d56cd39513566cd351720
  decide +kernel

theorem part_llrlrllrllrlllllrrllr : start.l.l.r.l.r.l.l.r.l.l.r.l.l.l.l.l.r.r.l.l.r.ok :=
  Work.join start.l.l.r.l.r.l.l.r.l.l.r.l.l.l.l.l.r.r.l.l.r (by decide +kernel) part_llrlrllrllrlllllrrllrl part_llrlrllrllrlllllrrllrr

theorem part_llrlrllrllrlllllrrll : start.l.l.r.l.r.l.l.r.l.l.r.l.l.l.l.l.r.r.l.l.ok :=
  Work.join start.l.l.r.l.r.l.l.r.l.l.r.l.l.l.l.l.r.r.l.l (by decide +kernel) part_llrlrllrllrlllllrrlll part_llrlrllrllrlllllrrllr

theorem part_llrlrllrllrlllllrrlr : start.l.l.r.l.r.l.l.r.l.l.r.l.l.l.l.l.r.r.l.r.ok := by
  apply Work.checked _ 0x7a743e19b38dc70d9c6e3700de4ee0d9c6ce80f3398e66ce0738dac6e0f61c6e37035a9ab59a81b59ad8399b386ce371c183ce1ae71b8dc1ce371b8073b878733b0e6738079c6ce1ce36703e61ec1b8e7073e703c6e06cd3d266c3669ad1b3636680eb98d9cc1e36371b83d871b637035a9ab5a00e66a6cc75a938d966399a0
  decide +kernel

theorem part_llrlrllrllrlllllrrl : start.l.l.r.l.r.l.l.r.l.l.r.l.l.l.l.l.r.r.l.ok :=
  Work.join start.l.l.r.l.r.l.l.r.l.l.r.l.l.l.l.l.r.r.l (by decide +kernel) part_llrlrllrllrlllllrrll part_llrlrllrllrlllllrrlr

theorem part_llrlrllrllrlllllrrrll : start.l.l.r.l.r.l.l.r.l.l.r.l.l.l.l.l.r.r.r.l.l.ok := by
  apply Work.checked _ 0x1b33699a2d693a94d635a5d6a26e1d31b398bd334e99b04d756b10e5ea2705e953379533ab394750ba93a51e9509ccd39c6c2f511ab662e93a50d5b2b345699ce2d9394ea56365a9ccb64734db0b693a50b56b344d5ab458d752acc560
  decide +kernel

theorem part_llrlrllrllrlllllrrrlrlll : start.l.l.r.l.r.l.l.r.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.l.ok := by
  apply Work.checked _ 0x1cf31e61e70ece03e4f20d9c6d49b3398d6c91b3398cd9a7363461b3638d9b1366c5ad88d8733669cc4d9c6ccd366d08d9c6b6626e34d8d5d3310d9c6b61b363a1b363a366c47035e4e8f387701e986cd4d63356c4d5ad345c8d69598e71ab527331b3536335c46cd8b4d6c53039c79c3b360ecd8757301ba3ce1e7079c3b3806ccd98cd66cd31359b31748d695a6a399b1d26cd8d4e71c8c6ccd98cd59b34d11b362d6b135b14da06cd8eb86730d9e70ec3b860e955ab369a8ba4e94d40
  decide +kernel

theorem part_llrlrllrllrlllllrrrlrllr : start.l.l.r.l.r.l.l.r.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.ok := by
  apply Work.checked _ 0x7cd8f037c0f47b036b2746c6d4dab623983b31ba1bcc3766cc6cd80766c3743761b96ad01cdec43c6eb01d8bab48d7a4398e5d51d68bab6621ae8d6036b66c1e366c6b606dc71d0db3621ecd8373366c0dad6c1cd9b1d01b335e49c6c1b64dd23671ce3706cd8e99ce81b3635cc369b1d0366cd8e8d9b1366c5ad88366d9b11ad9b0d6e360d9c738d706ce399b3a01b3c8d99b361b335b06cd8d72366c7403a66d725d268e80
  decide +kernel

theorem part_llrlrllrllrlllllrrrlrll : start.l.l.r.l.r.l.l.r.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.ok :=
  Work.join start.l.l.r.l.r.l.l.r.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l (by decide +kernel) part_llrlrllrllrlllllrrrlrlll part_llrlrllrllrlllllrrrlrllr

theorem part_llrlrllrllrlllllrrrlrlrll : start.l.l.r.l.r.l.l.r.l.l.r.l.l.l.l.l.r.r.r.l.r.l.r.l.l.ok := by
  apply Work.checked _ 0x1e64ecce61f361e03ae63c706f0e35a8ee366c366cd803c6ce35a1ab71b1d079b1a6e30ecd8d9366c720ecd8e39b1a1ad9a69b363500f38765c8771c723b339876cd87601cecd0eb46cd8e5cc0ece1d9a7079c726e343b36364d9b87200e5d31756cc274bd4474c763a3c782e6cda36366c6ce063a6798e85d99ad3a3608d73175b309d2f441cd9b0f360d6b0d9a9cd9a135a6d985b48d99b36345b549b54a3ce1e1ccd38d9b1ad41b66c3b0d6ac1d9b0f3835ab0da9b66846cd8d939c7387323a98d669a73363544d9a66cd8d45b5480
  decide +kernel

theorem part_llrlrllrllrlllllrrrlrlrlr : start.l.l.r.l.r.l.l.r.l.l.r.l.l.l.l.l.r.r.r.l.r.l.r.l.r.ok := by
  apply Work.checked _ 0x73f1c0dd4793ad8d03c7ce0de640db339c6c2769b43ad366c075ac4ec72da072d7313d235acd98798ec3a8738e8da761072f63c0e71cc6e39c1799b31ccd9c036cd399b09dc35ad35b00d9738dc274b974c47666cc3b1c6ccd66835acd61e63b0ea00
  decide +kernel

theorem part_llrlrllrllrlllllrrrlrlrl : start.l.l.r.l.r.l.l.r.l.l.r.l.l.l.l.l.r.r.r.l.r.l.r.l.ok :=
  Work.join start.l.l.r.l.r.l.l.r.l.l.r.l.l.l.l.l.r.r.r.l.r.l.r.l (by decide +kernel) part_llrlrllrllrlllllrrrlrlrll part_llrlrllrllrlllllrrrlrlrlr

theorem part_llrlrllrllrlllllrrrlrlrr : start.l.l.r.l.r.l.l.r.l.l.r.l.l.l.l.l.r.r.r.l.r.l.r.r.ok := by
  apply Work.checked _ 0x7e703e83ad8d1b38d5b31b371b0e6e37007e38371cc6e37074799b31ce366c01b731b1d0d5b8dc23ce33661d9b1a6cd8d907999ce30d6acd9a601d99cc35ccd8f370780ed361b8e356cc3b8d9b0d9b3600e6b56c1b66c6b907666c3b3639371a0f38d3661d9b1a9b8d8d9003ce1d721cecd83ce1d9c078c6cd8ea36ccc7a83b1d1ce1766d1b1b36367030d9b175a26b98bad9843b3361bad06e363974c35b363b0756cc06b8dc399b1766730c0ecd8d639c731ccc1d9a66cd8d5078cd9a66cd8d83c71b541b34d8d5b33468d9a71d2366c6a6cd8d68749ad335a6ac21e71ad91ce343ccd6a399a83ccd8d68e71ce1b2d07669a73363560396cd8e6366c272d56a47368db0d5b4d4d1a35b4761d200
  decide +kernel

theorem part_llrlrllrllrlllllrrrlrlr : start.l.l.r.l.r.l.l.r.l.l.r.l.l.l.l.l.r.r.r.l.r.l.r.ok :=
  Work.join start.l.l.r.l.r.l.l.r.l.l.r.l.l.l.l.l.r.r.r.l.r.l.r (by decide +kernel) part_llrlrllrllrlllllrrrlrlrl part_llrlrllrllrlllllrrrlrlrr

theorem part_llrlrllrllrlllllrrrlrl : start.l.l.r.l.r.l.l.r.l.l.r.l.l.l.l.l.r.r.r.l.r.l.ok :=
  Work.join start.l.l.r.l.r.l.l.r.l.l.r.l.l.l.l.l.r.r.r.l.r.l (by decide +kernel) part_llrlrllrllrlllllrrrlrll part_llrlrllrllrlllllrrrlrlr

theorem part_llrlrllrllrlllllrrrlrrl : start.l.l.r.l.r.l.l.r.l.l.r.l.l.l.l.l.r.r.r.l.r.r.l.ok := by
  apply Work.checked _ 0x1eb436ba0d9b590f987ab6681e36c8356cc366c75b06b99ab99a072f43b398d9b83a06cd8bb33623b1756cc41cba37666cc0dd5cd06cbc66ad9a680d9c66d6b41d33cd34e6881b33599a0db3626d6c47a4c6e71ad0db36236b626d690751ad9b16cd89ad8ba43d2b0d9b3635cc366c74366c66cd621ad9b16b626b4b40e8366f30738e790738f38767079c3ccd806b62cd5ccd163a59a8e959a3667319b33668c6ccd98cd66cc46cd8b5a4e94d81b363c99b0d6c79c3b83ae18355ab668b9394d06ee0e7839c730d9ba1d9b0eae60eb398780d59acd98ba4e5350d9a6b46cd8d9a1c0
  decide +kernel

theorem part_llrlrllrllrlllllrrrlrrrl : start.l.l.r.l.r.l.l.r.l.l.r.l.l.l.l.l.r.r.r.l.r.r.r.l.ok := by
  apply Work.checked _ 0x7d8f03e6c0f387a1dc39c7700f987b63b01bac8f3c1af300f499a6cb97384d6b48e61b36365c9a3c66c733a36744d9720396cdc1ae2eccd99a0738d730ea5ccd6a06cd8bb63706366c5d99b3441d9b0dd39b1cc6e366c039c738e707339b0bccd3671b00d9b1cb986b4e63ab6606cd8e8e96ce636e0e806cce97a271b06ceb686730d9e9e0ec3b860e559ad366c2e9394e9540
  decide +kernel

theorem part_llrlrllrllrlllllrrrlrrrr : start.l.l.r.l.r.l.l.r.l.l.r.l.l.l.l.l.r.r.r.l.r.r.r.r.ok := by
  apply Work.checked _ 0x1bd0f6706f20e7ce0de66c0399e706ccd9a2eb5a06ea4ec781ba938ead98738e1e37107a730e6c73705d9cc6cd9c03c71e706cce71b0bacd9a036cce66c272d7311e66738c35aad9a60eb3661ce3a00f3361cb5a770e075b1a399d479b361b9b006e67436cd88eccd8766c69b3079c66cc3b34cd9b1a01e63ad0eccd872d99b1e6c3c0375a1e3671ad81e70ece0eccd879b1b26cd006b98bad984e97a23639c6e176669b36831ccec70bab699a11d2f513683cc761d51b4ec26d3b0b91accd9a62ea4ea51e336699b36360f19d50ec786d51d3c2366c6a73636866b335a6b09ad33669b0ba900
  decide +kernel

theorem part_llrlrllrllrlllllrrrlrrr : start.l.l.r.l.r.l.l.r.l.l.r.l.l.l.l.l.r.r.r.l.r.r.r.ok :=
  Work.join start.l.l.r.l.r.l.l.r.l.l.r.l.l.l.l.l.r.r.r.l.r.r.r (by decide +kernel) part_llrlrllrllrlllllrrrlrrrl part_llrlrllrllrlllllrrrlrrrr

theorem part_llrlrllrllrlllllrrrlrr : start.l.l.r.l.r.l.l.r.l.l.r.l.l.l.l.l.r.r.r.l.r.r.ok :=
  Work.join start.l.l.r.l.r.l.l.r.l.l.r.l.l.l.l.l.r.r.r.l.r.r (by decide +kernel) part_llrlrllrllrlllllrrrlrrl part_llrlrllrllrlllllrrrlrrr

theorem part_llrlrllrllrlllllrrrlr : start.l.l.r.l.r.l.l.r.l.l.r.l.l.l.l.l.r.r.r.l.r.ok :=
  Work.join start.l.l.r.l.r.l.l.r.l.l.r.l.l.l.l.l.r.r.r.l.r (by decide +kernel) part_llrlrllrllrlllllrrrlrl part_llrlrllrllrlllllrrrlrr

theorem part_llrlrllrllrlllllrrrl : start.l.l.r.l.r.l.l.r.l.l.r.l.l.l.l.l.r.r.r.l.ok :=
  Work.join start.l.l.r.l.r.l.l.r.l.l.r.l.l.l.l.l.r.r.r.l (by decide +kernel) part_llrlrllrllrlllllrrrll part_llrlrllrllrlllllrrrlr

theorem part_llrlrllrllrlllllrrrrl : start.l.l.r.l.r.l.l.r.l.l.r.l.l.l.l.l.r.r.r.r.l.ok := by
  apply Work.checked _ 0x1ce366c3671b360cdc9c6c72ee13c3a705d4e88db3399a274e8b90d6ad989ba46ccd4d9a6b0ba93a50d9c6cd8738d9b066cbb13788dda274365d31bb11d2f384de20bb1c46d2e99b1d38e613a76174e886b58ba71b1bc4e3a6136ad9a23669b31b3636685acd366b09ab5a2e40
  decide +kernel

theorem part_llrlrllrllrlllllrrrrr : start.l.l.r.l.r.l.l.r.l.l.r.l.l.l.l.l.r.r.r.r.r.ok := by
  apply Work.checked _ 0x1bec3c3c6c6e0f987b06e3c6c03e2766c6e3707c3636c6e00f38f1e0f1e3c078f1e0f3c0e6c7361ccd9b073636c9bb036b2746cd8079c7361ce3c6c0e7b078dc1cf43c6e06ccdd271b0d9a6b1cd8d9a00fa3e703ad939c6b4839e87b361b36406f8e36c6e0f871b68dc01e78f06e780f3d07873d18e6ec0dcc9b5b11b360e758c739d06ed0db362366c03ce3c70e71e3c078f1e0de3c0f271d8ec361d33c66c1b64de60eb49cec0dad89e91d8f0f1800
  decide +kernel

theorem part_llrlrllrllrlllllrrrr : start.l.l.r.l.r.l.l.r.l.l.r.l.l.l.l.l.r.r.r.r.ok :=
  Work.join start.l.l.r.l.r.l.l.r.l.l.r.l.l.l.l.l.r.r.r.r (by decide +kernel) part_llrlrllrllrlllllrrrrl part_llrlrllrllrlllllrrrrr

theorem part_llrlrllrllrlllllrrr : start.l.l.r.l.r.l.l.r.l.l.r.l.l.l.l.l.r.r.r.ok :=
  Work.join start.l.l.r.l.r.l.l.r.l.l.r.l.l.l.l.l.r.r.r (by decide +kernel) part_llrlrllrllrlllllrrrl part_llrlrllrllrlllllrrrr

theorem part_llrlrllrllrlllllrr : start.l.l.r.l.r.l.l.r.l.l.r.l.l.l.l.l.r.r.ok :=
  Work.join start.l.l.r.l.r.l.l.r.l.l.r.l.l.l.l.l.r.r (by decide +kernel) part_llrlrllrllrlllllrrl part_llrlrllrllrlllllrrr

theorem part_llrlrllrllrlllllr : start.l.l.r.l.r.l.l.r.l.l.r.l.l.l.l.l.r.ok :=
  Work.join start.l.l.r.l.r.l.l.r.l.l.r.l.l.l.l.l.r (by decide +kernel) part_llrlrllrllrlllllrl part_llrlrllrllrlllllrr

theorem part_llrlrllrllrlllll : start.l.l.r.l.r.l.l.r.l.l.r.l.l.l.l.l.ok :=
  Work.join start.l.l.r.l.r.l.l.r.l.l.r.l.l.l.l.l (by decide +kernel) part_llrlrllrllrllllll part_llrlrllrllrlllllr

theorem part_llrlrllrllrllllrllllll : start.l.l.r.l.r.l.l.r.l.l.r.l.l.l.l.r.l.l.l.l.l.l.ok := by
  apply Work.checked _ 0x1e6cda1dc6c0eb66b0ecd80ee369ad0d9ce39c0766b4d46cd9cc036cd8761ce39c366c6cd0e71ce1ce366c09d9b0ec399b1acd4738e6399ac11b369b439b360e71b31ad351ce39c3669ad068d9b3586d9b06b2e669aa20f63876cd876701ec63d9c3b01cb9c763b06ce704e5ce3c70d9b08ecd8761ce39c366c6cd0e71ce1ce36702766c3a399cc6cd47339c399b040
  decide +kernel

theorem part_llrlrllrllrllllrlllllr : start.l.l.r.l.r.l.l.r.l.l.r.l.l.l.l.r.l.l.l.l.l.r.ok := by
  apply Work.checked _ 0x7d1ecd81cdad81f30fb00dcc71cda3b38766c1d9b0ecd80e71d8d6b0d66b46b3a03747670ece073b3586b66b400e73c1f06d639bc0dad31b4371b61b6636c073c39b83c7c0db1ce39c1b9c0dc99b1b5368e61bb0de0de1b28d9a6b4366d1bb0dce06cd8dc6803671ce3639c6e073639b0db60d9b3686d986cd9b0db3601cf0e70e7873837266c6d4da39839c6c738e70738e70e71b3439c7386ce701ad4d599ad353500f3d09dce9d06c1cbc6d86e36c1b8f1b603c5d89ba36c39b436c6da0e71b36c86cd8dc6c1cea39b87360079c78365cd8db0db603c761ce1b636c39d0f1b61ce073b0e70e71b8d86cd8366738d86cd8d9a366a366c6cd86cd6800
  decide +kernel

theorem part_llrlrllrllrllllrlllll : start.l.l.r.l.r.l.l.r.l.l.r.l.l.l.l.r.l.l.l.l.l.ok :=
  Work.join start.l.l.r.l.r.l.l.r.l.l.r.l.l.l.l.r.l.l.l.l.l (by decide +kernel) part_llrlrllrllrllllrllllll part_llrlrllrllrllllrlllllr

theorem part_llrlrllrllrllllrllllr : start.l.l.r.l.r.l.l.r.l.l.r.l.l.l.l.r.l.l.l.l.r.ok := by
  apply Work.checked _ 0x7ce0f27c51da70e5cf1b439c1ec700f93e2740
  decide +kernel

theorem part_llrlrllrllrllllrllll : start.l.l.r.l.r.l.l.r.l.l.r.l.l.l.l.r.l.l.l.l.ok :=
  Work.join start.l.l.r.l.r.l.l.r.l.l.r.l.l.l.l.r.l.l.l.l (by decide +kernel) part_llrlrllrllrllllrlllll part_llrlrllrllrllllrllllr

theorem part_llrlrllrllrllllrlllr : start.l.l.r.l.r.l.l.r.l.l.r.l.l.l.l.r.l.l.l.r.ok := by
  apply Work.checked _ 0x7ee1dc07ce68e73407c70ee1e1cf0e7839e1ce0e60f9c3b81b9a3730f1e1cda1e3c3c6d0763c01f1c3f31d80e9e78738687b8783ce1e1e3c39d839e1cf039c00
  decide +kernel

theorem part_llrlrllrllrllllrlll : start.l.l.r.l.r.l.l.r.l.l.r.l.l.l.l.r.l.l.l.ok :=
  Work.join start.l.l.r.l.r.l.l.r.l.l.r.l.l.l.l.r.l.l.l (by decide +kernel) part_llrlrllrllrllllrllll part_llrlrllrllrllllrlllr

theorem part_llrlrllrllrllllrllr : start.l.l.r.l.r.l.l.r.l.l.r.l.l.l.l.r.l.l.r.ok := by
  apply Work.checked _ 0x7c9bcce35c9ce407e6035e7a31c39e99b8783d63b00f38e706cb6673636c36d8076671b364d9b20ece366c9b36403a71ec8f27900
  decide +kernel

theorem part_llrlrllrllrllllrll : start.l.l.r.l.r.l.l.r.l.l.r.l.l.l.l.r.l.l.ok :=
  Work.join start.l.l.r.l.r.l.l.r.l.l.r.l.l.l.l.r.l.l (by decide +kernel) part_llrlrllrllrllllrlll part_llrlrllrllrllllrllr

theorem part_llrlrllrllrllllrlr : start.l.l.r.l.r.l.l.r.l.l.r.l.l.l.l.r.l.r.ok := by
  apply Work.checked _ 0x1f93cf46c3818d7d383e27d1e1cf839b07c8fa1b00fc3c1dda1f301e337670d86d6cd1b078db0739c73a83e63c80f1e687386f0dd86eb40d9b3b20e6ce79c06cd9bc01d9d3a1aec4ece17a21cd8d69e62f38400de8f07d8783cf46c386b766361bb346e0736c0e76a6ad9c41e7000
  decide +kernel

theorem part_llrlrllrllrllllrl : start.l.l.r.l.r.l.l.r.l.l.r.l.l.l.l.r.l.ok :=
  Work.join start.l.l.r.l.r.l.l.r.l.l.r.l.l.l.l.r.l (by decide +kernel) part_llrlrllrllrllllrll part_llrlrllrllrllllrlr

theorem part_llrlrllrllrllllrrlllll : start.l.l.r.l.r.l.l.r.l.l.r.l.l.l.l.r.r.l.l.l.l.l.ok := by
  apply Work.checked _ 0x7337474c73361b3639e4730399b34d4d9b1b340f19b34d58d9b1b341ccdaa0d9b1b2d91b36365b21ad3534d9a6b1ab0d86cd8d5a369b2d43a91b363568d9b1b2d43aa98d56b4d10f3639c73a0dc738e701d6c73346ce67301ad9b1ccd86cd8e71cc0ecd3535a6b406ce5b2366cda0e71b346b4d4738e70d9a6b41a366ad91cd9b06b2d9a6a88d9b1b2d91b369ad06ad4d3666a6ac361b356366b350ea40
  decide +kernel

theorem part_llrlrllrllrllllrrllllrl : start.l.l.r.l.r.l.l.r.l.l.r.l.l.l.l.r.r.l.l.l.l.r.l.ok := by
  apply Work.checked _ 0x6dc3c3d686d741b36c87ac375b03c6d903e1b1b8d9ba07339b073399ad8738d68738e8d9c435ad2d6935a5d20e6d91d9b0d6cd8399b361ccd681b359ad1ace86b4b5a4039c7a3c1b8e781b4da398db1b46d3a07c368e743d1b8736836731ce3986cd8e71ce0356cc6b4d4d53786a6b46b4d40371b86e3706cd39c6c1b8dc763c0d9b360dc6e3706cd9b03ac66da728e81f0da398f61b87368356cc36673346cd35a35639c6cd1ad3507a80
  decide +kernel

theorem part_llrlrllrllrllllrrllllrr : start.l.l.r.l.r.l.l.r.l.l.r.l.l.l.l.r.r.l.l.l.l.r.r.ok := by
  apply Work.checked _ 0x78de0e6e0da9d1b1cdb88d9839b1b361b3b1d878c1cf839b0dc74ec3b1d806d6c5d274a3a366ce3366c4d6c5d21ba5a6039e1ce1cf0f61c1b33699b06cd366d1b0e71cc6cd4738e70e66c0dab5660371b1b8dc1ad46b66b43ac3673c3986d9a0d7487334e746c3a3a6aad69a9a10
  decide +kernel

theorem part_llrlrllrllrllllrrllllr : start.l.l.r.l.r.l.l.r.l.l.r.l.l.l.l.r.r.l.l.l.l.r.ok :=
  Work.join start.l.l.r.l.r.l.l.r.l.l.r.l.l.l.l.r.r.l.l.l.l.r (by decide +kernel) part_llrlrllrllrllllrrllllrl part_llrlrllrllrllllrrllllrr

theorem part_llrlrllrllrllllrrllll : start.l.l.r.l.r.l.l.r.l.l.r.l.l.l.l.r.r.l.l.l.l.ok :=
  Work.join start.l.l.r.l.r.l.l.r.l.l.r.l.l.l.l.r.r.l.l.l.l (by decide +kernel) part_llrlrllrllrllllrrlllll part_llrlrllrllrllllrrllllr

theorem part_llrlrllrllrllllrrlllr : start.l.l.r.l.r.l.l.r.l.l.r.l.l.l.l.r.r.l.l.l.r.ok := by
  apply Work.checked _ 0x6ecdc4da0f272dc738739e076380ee3718e721b70f0f1b46d8dc1e38f1b603b66c3b4072d9ad1cda0d9b1cd86ce39c366c6ce03b35c8dad0766ad46d6803e706edc3c390769c35ce6c39c1ec7039d878738dc35b1b361b4d9b01dad1e703b5a3ad800
  decide +kernel

theorem part_llrlrllrllrllllrrlll : start.l.l.r.l.r.l.l.r.l.l.r.l.l.l.l.r.r.l.l.l.ok :=
  Work.join start.l.l.r.l.r.l.l.r.l.l.r.l.l.l.l.r.r.l.l.l (by decide +kernel) part_llrlrllrllrllllrrllll part_llrlrllrllrllllrrlllr

theorem part_llrlrllrllrllllrrllr : start.l.l.r.l.r.l.l.r.l.l.r.l.l.l.l.r.r.l.l.r.ok := by
  apply Work.checked _ 0x1b38f71cd1b39a07ccd9c39c6b601f3877039cd1ce70738d8e71cc3c703ce70dce0738d98e71b30d973346d4dac01f39c37380f786b61b8d680f70f06e70f383d87873a1e8f0e707381dce1e70371ad1ce68738d8e6d1d30ed1d800
  decide +kernel

theorem part_llrlrllrllrllllrrll : start.l.l.r.l.r.l.l.r.l.l.r.l.l.l.l.r.r.l.l.ok :=
  Work.join start.l.l.r.l.r.l.l.r.l.l.r.l.l.l.l.r.r.l.l (by decide +kernel) part_llrlrllrllrllllrrlll part_llrlrllrllrllllrrllr

theorem part_llrlrllrllrllllrrlrlll : start.l.l.r.l.r.l.l.r.l.l.r.l.l.l.l.r.r.l.r.l.l.l.ok := by
  apply Work.checked _ 0x1e7270d78dc33ce183c5b4f61c3d1b5ad06cd839b47d83607363c3b1b1ad9b0dd606d8d9707668dd8371d8d80ecd8e969d8b4366cd6803ccc72db1b3b06e0738f0e71ce1ce39c0e6c7361b6c1b366cb436b439b4d86d9b006b66c9b3643b364d9b20ed1c6b4d68d9b1366b46cd887638d69ad1ad26cd6366900
  decide +kernel

theorem part_llrlrllrllrllllrrlrllr : start.l.l.r.l.r.l.l.r.l.l.r.l.l.l.l.r.r.l.r.l.l.r.ok := by
  apply Work.checked _ 0x72d9b473d83686d3e8683c5a7363ad1bb036c6b60eb1b86e36c0d9c738e706e71ce00dce1e781ecd836b0db26d6c43d9c1e1ec36b30366cd86d9b01e368db1d8d839e3a6c0d9d1b1aec86b4e1d68dd83675d036c6b80e5ce398f169ac3674c762d3c5a00d99ce38e706d8d9b60dc35c761b38738db0d9d01cf0e70ec738399a7368d839c73a3b1e06cd9b0763761ba0d9b360756336b4d9474075b0e35a6b46cd89b35a366c43b471ad35a35a4d9ad1b34836cd8766c1ad35a366ca4d69ad1b3621b66c3b435666b4d4d500
  decide +kernel

theorem part_llrlrllrllrllllrrlrll : start.l.l.r.l.r.l.l.r.l.l.r.l.l.l.l.r.r.l.r.l.l.ok :=
  Work.join start.l.l.r.l.r.l.l.r.l.l.r.l.l.l.l.r.r.l.r.l.l (by decide +kernel) part_llrlrllrllrllllrrlrlll part_llrlrllrllrllllrrlrllr

theorem part_llrlrllrllrllllrrlrlr : start.l.l.r.l.r.l.l.r.l.l.r.l.l.l.l.r.r.l.r.l.r.ok := by
  apply Work.checked _ 0x1f383c9c7a70de39b839e0ec603e4f8a0
  decide +kernel

theorem part_llrlrllrllrllllrrlrl : start.l.l.r.l.r.l.l.r.l.l.r.l.l.l.l.r.r.l.r.l.ok :=
  Work.join start.l.l.r.l.r.l.l.r.l.l.r.l.l.l.l.r.r.l.r.l (by decide +kernel) part_llrlrllrllrllllrrlrll part_llrlrllrllrllllrrlrlr

theorem part_llrlrllrllrllllrrlrr : start.l.l.r.l.r.l.l.r.l.l.r.l.l.l.l.r.r.l.r.r.ok := by
  apply Work.checked _ 0x1fb1c1ee70ee01bc6738e7139c73883e3879c3b839e1ce1cf0e70681e5f1c0de727341e4ee1c73939c4e69ce200
  decide +kernel

theorem part_llrlrllrllrllllrrlr : start.l.l.r.l.r.l.l.r.l.l.r.l.l.l.l.r.r.l.r.ok :=
  Work.join start.l.l.r.l.r.l.l.r.l.l.r.l.l.l.l.r.r.l.r (by decide +kernel) part_llrlrllrllrllllrrlrl part_llrlrllrllrllllrrlrr

theorem part_llrlrllrllrllllrrl : start.l.l.r.l.r.l.l.r.l.l.r.l.l.l.l.r.r.l.ok :=
  Work.join start.l.l.r.l.r.l.l.r.l.l.r.l.l.l.l.r.r.l (by decide +kernel) part_llrlrllrllrllllrrll part_llrlrllrllrllllrrlr

theorem part_llrlrllrllrllllrrrl : start.l.l.r.l.r.l.l.r.l.l.r.l.l.l.l.r.r.r.l.ok := by
  apply Work.checked _ 0x6f9833e27cec7076e03d9ce1b8e7007f60783ee39a1f1b801ef607707ce0f239c6badc03e4787c339e803f07c1b3c7839ee0e0f1ae1ad3ce1c1e98de0d69dc6e0f3003c71b8dc70f1ae41b34dc6c371a72d1bc365c36720e71d386ce9d0753c8e9a39c7c4e8079a39b383cd1ce6c0d6cc72cce5d1a835a738d9c3d871b3a60d9aa79335a00f8b7cc1d3d870739e901cbe8f701df301d93d30e749e5ce0ee3700f9c1dc47ac38d9d738007b470f472d9b0dd701b366c6b61b073b361b5cc0d9ad9b0dd806ce743763b0371e93e21cec7600f1e1cd39e1b0dc6e381b34dc6d4371cc72d1bb8365c399c83d1d6c1b4d8738e9d079c6c3c8da68e799a1e713a000
  decide +kernel

theorem part_llrlrllrllrllllrrrr : start.l.l.r.l.r.l.l.r.l.l.r.l.l.l.l.r.r.r.r.ok := by
  apply Work.checked _ 0x1fc61bb8d730de340793ec3e03d374c39a766cd83839ce981f30f0e799ce0dd81b3666b46c1bb8e1b0e799b0dd8073639c753b20de70f383cc79c001f13f0e1f31e0f3b18dad9b36075ce0eb980d9eb0d800
  decide +kernel

theorem part_llrlrllrllrllllrrr : start.l.l.r.l.r.l.l.r.l.l.r.l.l.l.l.r.r.r.ok :=
  Work.join start.l.l.r.l.r.l.l.r.l.l.r.l.l.l.l.r.r.r (by decide +kernel) part_llrlrllrllrllllrrrl part_llrlrllrllrllllrrrr

theorem part_llrlrllrllrllllrr : start.l.l.r.l.r.l.l.r.l.l.r.l.l.l.l.r.r.ok :=
  Work.join start.l.l.r.l.r.l.l.r.l.l.r.l.l.l.l.r.r (by decide +kernel) part_llrlrllrllrllllrrl part_llrlrllrllrllllrrr

theorem part_llrlrllrllrllllr : start.l.l.r.l.r.l.l.r.l.l.r.l.l.l.l.r.ok :=
  Work.join start.l.l.r.l.r.l.l.r.l.l.r.l.l.l.l.r (by decide +kernel) part_llrlrllrllrllllrl part_llrlrllrllrllllrr

theorem part_llrlrllrllrllll : start.l.l.r.l.r.l.l.r.l.l.r.l.l.l.l.ok :=
  Work.join start.l.l.r.l.r.l.l.r.l.l.r.l.l.l.l (by decide +kernel) part_llrlrllrllrlllll part_llrlrllrllrllllr

theorem part_llrlrllrllrlllr : start.l.l.r.l.r.l.l.r.l.l.r.l.l.l.r.ok := by
  apply Work.checked _ 0x1f1e1b74f09b46e6731cce6136cd621cf1c70db88dcce639c7309b59ad840763b0f19b363698d9b1b713601b363e707dc3b807b36366c0f66c07a3ee1e03d9b1b3607b3601b66c4dad23749a36cd626d9b11b5b1360366c7b4dcc0f703d687990f731e701f4e81ecd83d6c03669b33601cb78f16d0dce23738d8e71b09b59b310ee1d66cc1b9c70739c6c6e3618db3399880f387706b66c6e6c4d86d3636b3589b900d9b1cfc703e6c7381ecd80e7a1ee30f66c036b3589b66c46d9b136b486e59ac4db3588db3626d9b101b363f387701ed36c07b360f66c07dc3c0f731e603d9b07b3601b4cd8e5a6c6cc00
  decide +kernel

theorem part_llrlrllrllrlll : start.l.l.r.l.r.l.l.r.l.l.r.l.l.l.ok :=
  Work.join start.l.l.r.l.r.l.l.r.l.l.r.l.l.l (by decide +kernel) part_llrlrllrllrllll part_llrlrllrllrlllr

theorem part_llrlrllrllrllrllll : start.l.l.r.l.r.l.l.r.l.l.r.l.l.r.l.l.l.l.ok := by
  apply Work.checked _ 0x6b9d46d93cb461ce366c1ce98e6c0d99cd58d96ce1aa369aac39c7531b3603cd39873b8dc3e087663a8e5cb926b6761b383074e39d30738e62d6936c71e386b518e747387368e7059b4dc398db1b87360b6710d9cb4b1ad2b57325d20dac9d9a3a1b38e70b9371b1b38746a1b35636572e4b6640771b1e0d6d8e8d83ad364d98759a9b3035b38e706ccd99ad81cb671b2cd960e5b38d6c03e4793c874ecc3b31d980d99cc5b3626d33369b1b0b5d311b2d362d6c4d559b352d517486ad3535a561d6365c366c6cd85d3362365ad1b29b2d4da8b66c4369ad2e91acb4d6c5a00
  decide +kernel

theorem part_llrlrllrllrllrlllrllll : start.l.l.r.l.r.l.l.r.l.l.r.l.l.r.l.l.l.r.l.l.l.l.ok := by
  apply Work.checked _ 0x7671ce0f4e360e71ce1f074cd8d9c73073a98e74c3639c7303b64d93687669b079c2d5a6a6ad3543cc5cc0f33986b66c1ce370e6c359b3439b1b61b1ad81ad66b0d6b60e71b27331ad58733536620
  decide +kernel
