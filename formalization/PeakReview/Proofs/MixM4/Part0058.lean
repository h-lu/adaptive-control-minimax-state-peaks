module

public import PeakReview.Proofs.MixM4.Part0057

/-! Mixed root 4, leaves 1139451 through 1158700 of the proposed subdivision.
The unsigned trace checks both children even if an earlier guard could have closed their parent. -/

@[expose] public section

namespace StatePeaks.Proof.Mesh.Fast.M4

set_option maxHeartbeats 40000000
set_option maxRecDepth 32768

theorem part_llrlrrrrlrlllrrrlr : start.l.l.r.l.r.r.r.r.l.r.l.l.l.r.r.r.l.r.ok := by
  apply Work.checked _ 0x6d368d9d8399b3836c6cd686cd8359ae46cd7341ad8d9b41b636b4366c0d9ad89d9b07670e1b64dc8da7606b4d999b32356a6cd8b66c435ab51b356a06b4d3a6cc68e726ccdb0e4399ac6cd8dc391b4d9b1b2d80e6c6b63cc1b1ae4d9b1b336340d5a9ae368b5c711b32d99366c73866cd8e7086cd5a8d69b32e64036c6c72d93686cd8dc365b26b640
  decide +kernel

theorem part_llrlrrrrlrlllrrrl : start.l.l.r.l.r.r.r.r.l.r.l.l.l.r.r.r.l.ok :=
  Work.join start.l.l.r.l.r.r.r.r.l.r.l.l.l.r.r.r.l (by decide +kernel) part_llrlrrrrlrlllrrrll part_llrlrrrrlrlllrrrlr

theorem part_llrlrrrrlrlllrrrrll : start.l.l.r.l.r.r.r.r.l.r.l.l.l.r.r.r.r.l.l.ok := by
  apply Work.checked _ 0x6b52d9b1b3618d9b1b358c366c6b36631b366c0d5ac66cd8d96c31b2d66cc61b2d99b318d9b20d9b1ad83699b1b4e3986d362d6a6d0d99b16d3621acd9a3699cc6ccb981b363670d9b1b381ccd8e66c3635a6c6ce1ad368d66c1cc3669b3467336399b0c1ccb98d96c8e66c6d361b36366c1c8d9a6cd1b32e636717320d9b1b361b36366c0d9b1b361ad368da74366c5b4e81ad4e66c6cb606cd8d9b0d9b1b3806ce98d6c0
  decide +kernel

theorem part_llrlrrrrlrlllrrrrlr : start.l.l.r.l.r.r.r.r.l.r.l.l.l.r.r.r.r.l.r.ok := by
  apply Work.checked _ 0x6cd8e70d8dc6e1b361b8e0d9a6cd866d38e6371b0d83667319ce36366c361ad2d9b1b361a0d99cb4d686ccd96c72e41ad3671b381acd9b1ce0e6cd366835b1b3660399d4e86cd839b474da1b2d8738d8da6d43671cc39b1c1b4e398dc730d6a9ad46cb6535b21b4da2d6a6b4074e39371b0d6ca6cb946ad4d9b3621b368cd69ad036a6cd6936c36c70d69b51b64e01ad39366cc72366c6cb61b38d9b0d66c36c60d9b1b361b2d36c61b33668d69b46d3a1cd8b69d00736370ce6c6e1366c6cd866cd8d9b08d9b1b3619b36366c31b36366c3366c6cd860d5a9cd8e2e6c711b8cb71c4d9b1b19b3639b081ccd69b4366c0
  decide +kernel

theorem part_llrlrrrrlrlllrrrrl : start.l.l.r.l.r.r.r.r.l.r.l.l.l.r.r.r.r.l.ok :=
  Work.join start.l.l.r.l.r.r.r.r.l.r.l.l.l.r.r.r.r.l (by decide +kernel) part_llrlrrrrlrlllrrrrll part_llrlrrrrlrlllrrrrlr

theorem part_llrlrrrrlrlllrrrrrl : start.l.l.r.l.r.r.r.r.l.r.l.l.l.r.r.r.r.r.l.ok := by
  apply Work.checked _ 0x6cd8d9b0d8e6c731ce3706c3666cd19b36399b0c3666cd19ccd8e66c31b4b669b361835b16cd8d6c346b6365b1b2d906cce6366c6cd81ccd8d9b1b360e6cd366c0d66c6cd80e66b53a1b398366c6d386cb9c1ad8d9b0d9c6b60e9c1acd9a3665b31b362d99074cd399cc35a9ad1ad3686d362d6a6d036cd3699cc06ccdb0e4d66cd1cd8dc1c8d6cc6d386cd8d9c35c6cd8398366c6cb61b36366c35c6b8369c1ab668da71b4c6cd8b69c01cd8dc2e71366c6d85ce2366c6cd85b63626cd8d9b0b6c6c43996c9b362d91b6362d9c4d9b16ce206cd69c366c0
  decide +kernel

theorem part_llrlrrrrlrlllrrrrrr : start.l.l.r.l.r.r.r.r.l.r.l.l.l.r.r.r.r.r.r.ok := by
  apply Work.checked _ 0x1b363666e18d69b36365b0359b3639c1d99b340e5c9b3399b11b359b0dce3580d5a9b333664732e64e6c6e19cd8dc21ad68d9ab940db46b4d5a1b360d6c7274dc6c391ad98db1c371cc6cdc1b6381b36365b0d71b1cce1b6383669b346b4da35a6d4366c66d368072da6356c7274dc70e43669d391b36396c3671b31b8c0732d4e6c6b85b8e239b1b16e389b36c366c3366d1cd84359ccb51ab5371c5b8e206e35a6b4366c0
  decide +kernel

theorem part_llrlrrrrlrlllrrrrr : start.l.l.r.l.r.r.r.r.l.r.l.l.l.r.r.r.r.r.ok :=
  Work.join start.l.l.r.l.r.r.r.r.l.r.l.l.l.r.r.r.r.r (by decide +kernel) part_llrlrrrrlrlllrrrrrl part_llrlrrrrlrlllrrrrrr

theorem part_llrlrrrrlrlllrrrr : start.l.l.r.l.r.r.r.r.l.r.l.l.l.r.r.r.r.ok :=
  Work.join start.l.l.r.l.r.r.r.r.l.r.l.l.l.r.r.r.r (by decide +kernel) part_llrlrrrrlrlllrrrrl part_llrlrrrrlrlllrrrrr

theorem part_llrlrrrrlrlllrrr : start.l.l.r.l.r.r.r.r.l.r.l.l.l.r.r.r.ok :=
  Work.join start.l.l.r.l.r.r.r.r.l.r.l.l.l.r.r.r (by decide +kernel) part_llrlrrrrlrlllrrrl part_llrlrrrrlrlllrrrr

theorem part_llrlrrrrlrlllrr : start.l.l.r.l.r.r.r.r.l.r.l.l.l.r.r.ok :=
  Work.join start.l.l.r.l.r.r.r.r.l.r.l.l.l.r.r (by decide +kernel) part_llrlrrrrlrlllrrl part_llrlrrrrlrlllrrr

theorem part_llrlrrrrlrlllr : start.l.l.r.l.r.r.r.r.l.r.l.l.l.r.ok :=
  Work.join start.l.l.r.l.r.r.r.r.l.r.l.l.l.r (by decide +kernel) part_llrlrrrrlrlllrl part_llrlrrrrlrlllrr

theorem part_llrlrrrrlrlll : start.l.l.r.l.r.r.r.r.l.r.l.l.l.ok :=
  Work.join start.l.l.r.l.r.r.r.r.l.r.l.l.l (by decide +kernel) part_llrlrrrrlrllll part_llrlrrrrlrlllr

theorem part_llrlrrrrlrllrll : start.l.l.r.l.r.r.r.r.l.r.l.l.r.l.l.ok := by
  apply Work.checked _ 0x1b53e436a7a0d9ad356a1e740b957a3c5a1ab5355ab43a6ad41c3ce15b58e89e70bc4e9b4da1b1d39c06cab656a366c59a9b362b943655b2a6cd8b35366c56ca06c752cd36b466c6d1d4ed0f03566ad1b2b94db16a1acd63569ce2d037aa3d500f1c78e1e70ec16e536e43a6b91b7283a9aad51b6a09cbce136c7871ace68d0f2792ed8d87035b89cce9875356cd8c0d69ad46b4e8d399d2365a738b41ce36c6d60366c3b196f427670ad6b473846d8cf318d8e715b362d1cb70dc356d86d806ad35a39997331aad4356b46ad35a06e370f3a1d8035c9b2e6c61ab653659ce2d03672b4d686cd584
  decide +kernel

theorem part_llrlrrrrlrllrlrl : start.l.l.r.l.r.r.r.r.l.r.l.l.r.l.r.l.ok := by
  apply Work.checked _ 0x6b4d4b6c716ce272b944d96b4e88
  decide +kernel

theorem part_llrlrrrrlrllrlrrl : start.l.l.r.l.r.r.r.r.l.r.l.l.r.l.r.r.l.ok := by
  apply Work.checked _ 0x6d2d5ac365b52371ad0d7316b4d686b3968b59ad11cb68e5b20d66b1acd61ad2d66b06cd8e5b06b358d66b0d9b16b4d68369ad1b2d680e6c6e16e389ad68d672d0da9ad5a0b66c736846d635b0d9b582d9b1cd84d69cb46cd86b4d5a35a6b416cda369b420
  decide +kernel

theorem part_llrlrrrrlrllrlrrrll : start.l.l.r.l.r.r.r.r.l.r.l.l.r.l.r.r.r.l.l.ok := by
  apply Work.checked _ 0x1b4da639b660d8d99b3631ccd9b186d36639ad80e65a9b8e2d9c46b4d8b671a4d9a6d85ad3688735a395a732d9c40d6c73875b06d673438738e790da6d8f075b01ad8d8e5ce1b360e71e835a6ccce646b36396e1b3601ab53596a8dc71a5ae4e8d46d8e32db1c64366b46b3596b2039d9197336366c68db1b2d6c0e9b587073394da35c6ce26d83699ad4d81b638d9a6cd870ec9ab56c0e766618d9ae1ac6d8e635c1ad8d8d9a6ad86c1ad8e3669b361c36c6b58c0e5729ad1b638b66c4d5cc86b4cd5a9ad00
  decide +kernel

theorem part_llrlrrrrlrllrlrrrlr : start.l.l.r.l.r.r.r.r.l.r.l.l.r.l.r.r.r.l.r.ok := by
  apply Work.checked _ 0x78bd1356ce0d99ad8d8731ab568d99ad8d80d69cad1ab5369c5cb21b369ad039e4bc873721d35cc39b5075355cb2d439b50369cb586f21e31b63366c6366b630d6c6b631d35b01cae5395cc8db1b16d3626cd8b66c6c4371ab94e57281e2ed84e573c8e0e719ae70d7074e3a741aae65a8d9b1a7335c366c0395a72b46d362d9366c5b3886d8e569cae500
  decide +kernel

theorem part_llrlrrrrlrllrlrrrl : start.l.l.r.l.r.r.r.r.l.r.l.l.r.l.r.r.r.l.ok :=
  Work.join start.l.l.r.l.r.r.r.r.l.r.l.l.r.l.r.r.r.l (by decide +kernel) part_llrlrrrrlrllrlrrrll part_llrlrrrrlrllrlrrrlr

theorem part_llrlrrrrlrllrlrrrrl : start.l.l.r.l.r.r.r.r.l.r.l.l.r.l.r.r.r.r.l.ok := by
  apply Work.checked _ 0x6cd8d6c2d9a6cd86c4d5b345b36356c2365b3616ad8d96a26b58d66cd10d9b1b16cd366c3631b36366c2d969b2d446cd8d6c2d9a6cd86c4d6cc5b3635b083669b361c69b36366c38c6b668ccd66cd8646cd366c38d365b1b2d91b0d96b616cd9a3306b3668e6c6b60dad3668366c6c6ce35b0db03999ac3669b361b46cd8d9b0da1b538d9a6cd8706ce3670e5c80d9ad62786d8c6b58b669b36139b2366b62706b36c2db14d96d88d6c5b3626cd90d69ab45acd9b0c9b3662d9ac46cd35b0b5ac64d96cd880
  decide +kernel

theorem part_llrlrrrrlrllrlrrrrr : start.l.l.r.l.r.r.r.r.l.r.l.l.r.l.r.r.r.r.r.ok := by
  apply Work.checked _ 0x1d35ad83743636c66ce31b8d6c61b93a70e6d980d9c5a9b638b6711ad368b71c64d9b1b3616b4d6886b4e56a36716a9b638b69c40dc9ae46ccd6c6e0f18d5cccd1b3634d7386cd806acd5a3671974e34738cb950d5ad1ab4d65a80f465ad70d9b18e9ad9a0dd9186d38d4d6359ad1b3627360da6c6d3394d681adb0db18e760f518d9b1c6e38c74cd9b1874e35b3463a9ad680d69ac738b9935686b3569ad00
  decide +kernel

theorem part_llrlrrrrlrllrlrrrr : start.l.l.r.l.r.r.r.r.l.r.l.l.r.l.r.r.r.r.ok :=
  Work.join start.l.l.r.l.r.r.r.r.l.r.l.l.r.l.r.r.r.r (by decide +kernel) part_llrlrrrrlrllrlrrrrl part_llrlrrrrlrllrlrrrrr

theorem part_llrlrrrrlrllrlrrr : start.l.l.r.l.r.r.r.r.l.r.l.l.r.l.r.r.r.ok :=
  Work.join start.l.l.r.l.r.r.r.r.l.r.l.l.r.l.r.r.r (by decide +kernel) part_llrlrrrrlrllrlrrrl part_llrlrrrrlrllrlrrrr

theorem part_llrlrrrrlrllrlrr : start.l.l.r.l.r.r.r.r.l.r.l.l.r.l.r.r.ok :=
  Work.join start.l.l.r.l.r.r.r.r.l.r.l.l.r.l.r.r (by decide +kernel) part_llrlrrrrlrllrlrrl part_llrlrrrrlrllrlrrr

theorem part_llrlrrrrlrllrlr : start.l.l.r.l.r.r.r.r.l.r.l.l.r.l.r.ok :=
  Work.join start.l.l.r.l.r.r.r.r.l.r.l.l.r.l.r (by decide +kernel) part_llrlrrrrlrllrlrl part_llrlrrrrlrllrlrr

theorem part_llrlrrrrlrllrl : start.l.l.r.l.r.r.r.r.l.r.l.l.r.l.ok :=
  Work.join start.l.l.r.l.r.r.r.r.l.r.l.l.r.l (by decide +kernel) part_llrlrrrrlrllrll part_llrlrrrrlrllrlr

theorem part_llrlrrrrlrllrrl : start.l.l.r.l.r.r.r.r.l.r.l.l.r.r.l.ok := by
  apply Work.checked _ 0x1b362e5c9d8936e46e1b68dc1b6a8dc16f8e1368eb86e38731d369b60e60f271e4bb63c1c35ac0db2a738b3539c59a8754d55ce2cd40d983b362733639c7382dbc91b86da3706cdca6e54367381b360369ad1d35a8359d38ae716a1cd5ad04
  decide +kernel

theorem part_llrlrrrrlrllrrrl : start.l.l.r.l.r.r.r.r.l.r.l.l.r.r.r.l.ok := by
  apply Work.checked _ 0x6b4d68b69c5b4e26d8e2da711365b4d688
  decide +kernel

theorem part_llrlrrrrlrllrrrrl : start.l.l.r.l.r.r.r.r.l.r.l.l.r.r.r.r.l.ok := by
  apply Work.checked _ 0x73335b1ad1ce0e6c6e1ce1b4d6a396d839b1ad80d6732d46ad39b1b85b8e20
  decide +kernel

theorem part_llrlrrrrlrllrrrrrl : start.l.l.r.l.r.r.r.r.l.r.l.l.r.r.r.r.r.l.ok := by
  apply Work.checked _ 0x1b8e3670d9ce1d0d69ad0d9adc873686d370e6d06d4d5ad0e6c1b8e371c3673876035b1b6c1b4d86cce61b39b0d9b06e6368d9b0d9b361ae606e70e393671d8c367361b1b636c0d66b46b8e5972c86cdb40e5e4e1b38f235b1b8f01d3974e81ad98dc3a6d81ad8d6a74b4da5a0e6b600
  decide +kernel

theorem part_llrlrrrrlrllrrrrrr : start.l.l.r.l.r.r.r.r.l.r.l.l.r.r.r.r.r.r.ok := by
  apply Work.checked _ 0x1b35c39b4369b87368369ad66c1cda0dc71b8e1b39c3b0366b91b33b1b0f18d5b2d1b34d6c6b601acd5a8e5974b46ce32e7190d6b46b35a07357436e43a6b986da83a72cba669d2c1b6a035a6766c1d9ac386cd8e675b01ab536657328d56a9b8e33371c668359ab51ad355aa0732f24e72731d9c3978720f271ab9a730356aa6ad4d9c59ccb075356ad4074d5ad83764363667336346e366c6c1d35b0dd903965ccd1ae4da2dc71a4736370d3366c6d8730d96c6b45b3639b0d886b395a8d65cb46b4d8b671a40ece1ce4739a6b606d366c72d83ad607938e790ea6b8e473669cb601ce2cd94db1b8666ce2c39b1b86726e363346cd8d9b0e34d9b1cd8660d56a6ce32d946ccae658e6c6e199b8d8cc00
  decide +kernel

theorem part_llrlrrrrlrllrrrrr : start.l.l.r.l.r.r.r.r.l.r.l.l.r.r.r.r.r.ok :=
  Work.join start.l.l.r.l.r.r.r.r.l.r.l.l.r.r.r.r.r (by decide +kernel) part_llrlrrrrlrllrrrrrl part_llrlrrrrlrllrrrrrr

theorem part_llrlrrrrlrllrrrr : start.l.l.r.l.r.r.r.r.l.r.l.l.r.r.r.r.ok :=
  Work.join start.l.l.r.l.r.r.r.r.l.r.l.l.r.r.r.r (by decide +kernel) part_llrlrrrrlrllrrrrl part_llrlrrrrlrllrrrrr

theorem part_llrlrrrrlrllrrr : start.l.l.r.l.r.r.r.r.l.r.l.l.r.r.r.ok :=
  Work.join start.l.l.r.l.r.r.r.r.l.r.l.l.r.r.r (by decide +kernel) part_llrlrrrrlrllrrrl part_llrlrrrrlrllrrrr

theorem part_llrlrrrrlrllrr : start.l.l.r.l.r.r.r.r.l.r.l.l.r.r.ok :=
  Work.join start.l.l.r.l.r.r.r.r.l.r.l.l.r.r (by decide +kernel) part_llrlrrrrlrllrrl part_llrlrrrrlrllrrr

theorem part_llrlrrrrlrllr : start.l.l.r.l.r.r.r.r.l.r.l.l.r.ok :=
  Work.join start.l.l.r.l.r.r.r.r.l.r.l.l.r (by decide +kernel) part_llrlrrrrlrllrl part_llrlrrrrlrllrr

theorem part_llrlrrrrlrll : start.l.l.r.l.r.r.r.r.l.r.l.l.ok :=
  Work.join start.l.l.r.l.r.r.r.r.l.r.l.l (by decide +kernel) part_llrlrrrrlrlll part_llrlrrrrlrllr

theorem part_llrlrrrrlrlrllll : start.l.l.r.l.r.r.r.r.l.r.l.r.l.l.l.l.ok := by
  apply Work.checked _ 0x1ab54d56a8d56a9cab950
  decide +kernel

theorem part_llrlrrrrlrlrlllrll : start.l.l.r.l.r.r.r.r.l.r.l.r.l.l.l.r.l.l.ok := by
  apply Work.checked _ 0x1b36366c3366c6ccd986369ad16cd8d9b08d9b1b3619b33663666ce0c6b6366c3366c6cd84366c6cb61b32e64d56cc86cd68d9b1b2d81b33661b36399cc33699ace1ad3635a6d06366c6cd866cd8d9b0c0d6c6b60d9b1b2d98763a89b3668d9ad06b34da66cc3569acb583a9b606ccd98d99b30e4f51b1366c6cd86d8ec23699ad386b4d8d6a6d06ab668d65ad3609b34d9b0d9a6b2d601ab5356a356a72ce5818d973626cd1b6368d9ad1371b3606e2d9ad139b1b239c5ad35b09cd8d906d3a1ad68b6c4e5a36c5c9ad0da6b46cd6c26cdb06b46cd365b0b59b2d44db17208
  decide +kernel

theorem part_llrlrrrrlrlrlllrlr : start.l.l.r.l.r.r.r.r.l.r.l.r.l.l.l.r.l.r.ok := by
  apply Work.checked _ 0x1ad366c365b1b2d90db35835ad1b36366c1db03666cd866acd5a89b36359b3611b36366c365b1acb6439ad36680d66b1ad35a1acd6359ad035b1b60d97389b36366c34e98732d3669cd8725ad3668d06b4d5ac35a6ad606365b26b46cb7136686d8b66b44d72365b3626b906d8e86cb4d99c3715c9b358d368366b46cd6830
  decide +kernel

theorem part_llrlrrrrlrlrlllrl : start.l.l.r.l.r.r.r.r.l.r.l.r.l.l.l.r.l.ok :=
  Work.join start.l.l.r.l.r.r.r.r.l.r.l.r.l.l.l.r.l (by decide +kernel) part_llrlrrrrlrlrlllrll part_llrlrrrrlrlrlllrlr

theorem part_llrlrrrrlrlrlllrr : start.l.l.r.l.r.r.r.r.l.r.l.r.l.l.l.r.r.ok := by
  apply Work.checked _ 0x6cd68b5a6ad84d96e2369ad16b366c26cb6c4366ad1b2d9356c86ce6c1ad1ad8d9b0b66c6cd84e6c5b35a20e9c39c5c9b63386e2b9c4d9a6cb61a6d8c1b68e9ad04d69b1b8d361ad935a35b26cd066b2d66c365b1733488d9a6cd85acd96c26d8b645ab5365b22dad14da6b17286cd8d9b0cd96c6cb644d9b45acd5b08b66c6cd866b363699acc26ad4d96c8d9b34446d8d8d8b65c9ac35a6cb586ce26d3619b3668d6b439c309b62db135a369726b0d9b16e29b2dc46b4d9b0b66c4d9720d9a6cd1cb4d635a6c10
  decide +kernel

theorem part_llrlrrrrlrlrlllr : start.l.l.r.l.r.r.r.r.l.r.l.r.l.l.l.r.ok :=
  Work.join start.l.l.r.l.r.r.r.r.l.r.l.r.l.l.l.r (by decide +kernel) part_llrlrrrrlrlrlllrl part_llrlrrrrlrlrlllrr

theorem part_llrlrrrrlrlrlll : start.l.l.r.l.r.r.r.r.l.r.l.r.l.l.l.ok :=
  Work.join start.l.l.r.l.r.r.r.r.l.r.l.r.l.l.l (by decide +kernel) part_llrlrrrrlrlrllll part_llrlrrrrlrlrlllr

theorem part_llrlrrrrlrlrllrl : start.l.l.r.l.r.r.r.r.l.r.l.r.l.l.r.l.ok := by
  apply Work.checked _ 0x6b4d68d5a6ad4359ad1ab5356a0
  decide +kernel

theorem part_llrlrrrrlrlrllrrl : start.l.l.r.l.r.r.r.r.l.r.l.r.l.l.r.r.l.ok := by
  apply Work.checked _ 0x6cd8b5a6cb61396d2365b3589ad90d66ad16cd366c29b2d9ac46d2d66ad135b20cd66cd16b635a26ce6c46b46b4d5a8d96c6cb64366cd6835a1b36366c2d5a9b2d44d9ac6cd9a235a3669b3616cd8d96c26d366b446b418d9a6d86da386b64e68d9a6c16cb64d68d6c9ad0d95b629ad46cb9b135a08d6cd89b346cd936b41ad9ac4db235b26d05ab6365a8b65b26cb644db16b4d5a88d9a6cd16cd8d9b09b2d6c6cd843669b3456cd8d9b0a6cd8b5a6cd146ad3568b65b1b2d91365ab4d5a8831b64e3a636c716d3835b26cd1b36364dcd81adb135a35b26b410
  decide +kernel

theorem part_llrlrrrrlrlrllrrr : start.l.l.r.l.r.r.r.r.l.r.l.r.l.l.r.r.r.ok := by
  apply Work.checked _ 0x1b2db136c68d9b1b89b366c0db16cd689ad91b2d9b1369b20cd9ad16b4d5a89b2dc46cd8b5b1ab61365b886b35a35a6b61366d83635a6ad45ab64d96c89b2d9ad10635b26d1ae4e86cdb0d8b5b26d06b4d8d69b60d726b46b64e682366c5cd8a6b66c46cb59ac4d6cd886cd8d9b1366cd82d96cd89ad9b106b4d68b65b1b2d91365b35a22d9a6cd85b36365b09ad35a35a6b61135a6ad85b2d9365b226e2d69ad116cd8d9b0b65b1b2d913716b6356c221b4e3a636c9c74c39c5b29ad91b362d9b44d5b886cd8d935b0b66c5ce29ae7100
  decide +kernel

theorem part_llrlrrrrlrlrllrr : start.l.l.r.l.r.r.r.r.l.r.l.r.l.l.r.r.ok :=
  Work.join start.l.l.r.l.r.r.r.r.l.r.l.r.l.l.r.r (by decide +kernel) part_llrlrrrrlrlrllrrl part_llrlrrrrlrlrllrrr

theorem part_llrlrrrrlrlrllr : start.l.l.r.l.r.r.r.r.l.r.l.r.l.l.r.ok :=
  Work.join start.l.l.r.l.r.r.r.r.l.r.l.r.l.l.r (by decide +kernel) part_llrlrrrrlrlrllrl part_llrlrrrrlrlrllrr

theorem part_llrlrrrrlrlrll : start.l.l.r.l.r.r.r.r.l.r.l.r.l.l.ok :=
  Work.join start.l.l.r.l.r.r.r.r.l.r.l.r.l.l (by decide +kernel) part_llrlrrrrlrlrlll part_llrlrrrrlrlrllr

theorem part_llrlrrrrlrlrlrll : start.l.l.r.l.r.r.r.r.l.r.l.r.l.r.l.l.ok := by
  apply Work.checked _ 0x6b5355aa355aa6ab950
  decide +kernel

theorem part_llrlrrrrlrlrlrlrllll : start.l.l.r.l.r.r.r.r.l.r.l.r.l.r.l.r.l.l.l.l.ok := by
  apply Work.checked _ 0x1ad368db270d5b46b64da0d6c6d83c98da66d31ad3635a6c1e8f4239b1729b391b35a36c4e706cd8b66c5365ca356c6cb646d629ce366b406ad2d5a9ad0d596d8b4d6886cb4dc9c6e30d66b1ab535a680e56c6dc3361b2cd8e738786b41b3636c1cc6d36398da6c6d360d6c6d83ce186e2b66b453716ca36c6b45ad366c326cd6366d10db19ad356c26b711b1ad68cb66c6cd864d9b16d8c83ab56cd191ab5356a356a6cb36581d3a0d9b26c6ce6c386cb5368d9cd89b6072b4b56a6b4356c5b8b4da2039e16736c2c6cd68d9ad0b4d9ad1b35a168763a2d36c745a366ad46cd685c9b356a366b42e40e9d0
  decide +kernel

theorem part_llrlrrrrlrlrlrlrlllr : start.l.l.r.l.r.r.r.r.l.r.l.r.l.r.l.r.l.l.l.r.ok := by
  apply Work.checked _ 0x1ad36369c35a9b46b64da0d5a9ad1ab535a86b64da2d5b29ad40d69b346d33698d69c6b4e036c71d8c6d93636c706cb6535b2366d1ad4d6a1b39b40d5b29ad46cd8b9c53673620753666d8e1b4e36c700d6a6b46b535a1ad368b56a6b41b638d8db1c6c366c9c6c6cdc38d836c741ccd8da66d30d9b16b4da1b4d8b69b106b64da39ce1c365a9b46ce6c4db03656e29ab51b2b66c5365b286cb9b135b234d95b35a29b8b65035a73391ad4da36c9b0d6a6d1ad4da00db1b616c9b636c2d91b35a366c3366c6cd84d9ad1b3619b36366c21d8e2d939c5b2366c6cd85b636c26cd8d9b0b6c6d840e6738b5395a1b35a740
  decide +kernel

theorem part_llrlrrrrlrlrlrlrlll : start.l.l.r.l.r.r.r.r.l.r.l.r.l.r.l.r.l.l.l.ok :=
  Work.join start.l.l.r.l.r.r.r.r.l.r.l.r.l.r.l.r.l.l.l (by decide +kernel) part_llrlrrrrlrlrlrlrllll part_llrlrrrrlrlrlrlrlllr

theorem part_llrlrrrrlrlrlrlrllrll : start.l.l.r.l.r.r.r.r.l.r.l.r.l.r.l.r.l.l.r.l.l.ok := by
  apply Work.checked _ 0x6d8db0
  decide +kernel

theorem part_llrlrrrrlrlrlrlrllrlrl : start.l.l.r.l.r.r.r.r.l.r.l.r.l.r.l.r.l.l.r.l.r.l.ok := by
  apply Work.checked _ 0x1cdb0b36c6d85a35a9ad1ad356a169ab535a35a6ad42d0db26d9169ad936c8b46b4d66b0d96b3582d935a6b35a1b2d66b05b20
  decide +kernel

theorem part_llrlrrrrlrlrlrlrllrlrrll : start.l.l.r.l.r.r.r.r.l.r.l.r.l.r.l.r.l.l.r.l.r.r.l.l.ok := by
  apply Work.checked _ 0x1b38d9c3c6b473b0369b36366b036cd8ec366c707969cce80d9c6c76c7606ce635ac6c1b671b0db338d9c700db1b619cc9b3633c711b36368d8d9a6c6366cd86b66c1cc6cd68d9b0c1ce2d4e716c8d9b19b326d8da34e6c6d86035a6d1b64da2ec714d6a6d1ce286ce716a74b503a738b46f317388753ad1d6856b693ad228dd8ec2bc9d190db1d80d66cd1b36366c1d69b341ce34e71a1b34d9b0d8d99b31b336706c3a71b34d9b0e06cd366c366c6d60db34d9b039c6c738d8359b346ccd98d99b3075a6cd81b9368e70da6d1ce01b4e35aa6d46d4da2738da9d03674e39c4d7481ab5395b4dac28d5a9b5a36c2b6a6d146ad4db1b615b4d8a0d6ac6b580
  decide +kernel

theorem part_llrlrrrrlrlrlrlrllrlrrlr : start.l.l.r.l.r.r.r.r.l.r.l.r.l.r.l.r.l.l.r.l.r.r.l.r.ok := by
  apply Work.checked _ 0x1cb4d99cc66c3726ce2d6c60d5aa78e2d3671686d4d5732d0366b4d86cd83663c56c9ad35ac6706ad4d969b2d0d6a6ad35681b35a6366c1b30
  decide +kernel

theorem part_llrlrrrrlrlrlrlrllrlrrl : start.l.l.r.l.r.r.r.r.l.r.l.r.l.r.l.r.l.l.r.l.r.r.l.ok :=
  Work.join start.l.l.r.l.r.r.r.r.l.r.l.r.l.r.l.r.l.l.r.l.r.r.l (by decide +kernel) part_llrlrrrrlrlrlrlrllrlrrll part_llrlrrrrlrlrlrlrllrlrrlr

theorem part_llrlrrrrlrlrlrlrllrlrrrl : start.l.l.r.l.r.r.r.r.l.r.l.r.l.r.l.r.l.l.r.l.r.r.r.l.ok := by
  apply Work.checked _ 0x1b4ce63699b3835a9b361d8d6b03a6cd6359b3035b26d91b1ad368d8366c7370e1b336366cd86d81b3366c1b4e63666c35c9b46d3660d874cda760db0d66b1b36399a183699b31b4cd9c1d8d5a8f1d81ae70d66d31acda701ad9368d9c35a6d1b381b638ec6369b1b63836c9ac6e4d986d35a369ad03c9b38dc70d66d1ad8e0365b49b2d91b3686b5935a8d9b403a71a69ad94d6ca3536c6e1d3a06ccd6a9b51a9b38e9c035768a74f29d721686ad4b9e1574e8a8ea5e3b42b5b26ada4520d66cd196cd366c29b358b6b146ad98d96ce0b59acd19366d86cd621b34d9b0d2d9b1b39864db196cd366c3235a6cd8763866d33663699b4e0e26e35b0cd66cd19075768a35a6ad46ad4d5a83a740
  decide +kernel

theorem part_llrlrrrrlrlrlrlrllrlrrrr : start.l.l.r.l.r.r.r.r.l.r.l.r.l.r.l.r.l.l.r.l.r.r.r.r.ok := by
  apply Work.checked _ 0x1e2bac64e5e26cd366c3398355aa6d8db0b4d9b1686ad4f1c5a738b40d9ad3686cda60db0dc56b46b68cf1c4d6e21ce8ad68dac727c1b336606ce5a6c36730730
  decide +kernel

theorem part_llrlrrrrlrlrlrlrllrlrrr : start.l.l.r.l.r.r.r.r.l.r.l.r.l.r.l.r.l.l.r.l.r.r.r.ok :=
  Work.join start.l.l.r.l.r.r.r.r.l.r.l.r.l.r.l.r.l.l.r.l.r.r.r (by decide +kernel) part_llrlrrrrlrlrlrlrllrlrrrl part_llrlrrrrlrlrlrlrllrlrrrr

theorem part_llrlrrrrlrlrlrlrllrlrr : start.l.l.r.l.r.r.r.r.l.r.l.r.l.r.l.r.l.l.r.l.r.r.ok :=
  Work.join start.l.l.r.l.r.r.r.r.l.r.l.r.l.r.l.r.l.l.r.l.r.r (by decide +kernel) part_llrlrrrrlrlrlrlrllrlrrl part_llrlrrrrlrlrlrlrllrlrrr

theorem part_llrlrrrrlrlrlrlrllrlr : start.l.l.r.l.r.r.r.r.l.r.l.r.l.r.l.r.l.l.r.l.r.ok :=
  Work.join start.l.l.r.l.r.r.r.r.l.r.l.r.l.r.l.r.l.l.r.l.r (by decide +kernel) part_llrlrrrrlrlrlrlrllrlrl part_llrlrrrrlrlrlrlrllrlrr

theorem part_llrlrrrrlrlrlrlrllrl : start.l.l.r.l.r.r.r.r.l.r.l.r.l.r.l.r.l.l.r.l.ok :=
  Work.join start.l.l.r.l.r.r.r.r.l.r.l.r.l.r.l.r.l.l.r.l (by decide +kernel) part_llrlrrrrlrlrlrlrllrll part_llrlrrrrlrlrlrlrllrlr

theorem part_llrlrrrrlrlrlrlrllrrl : start.l.l.r.l.r.r.r.r.l.r.l.r.l.r.l.r.l.l.r.r.l.ok := by
  apply Work.checked _ 0x6b4d8e956a6ad4366b535a0
  decide +kernel

theorem part_llrlrrrrlrlrlrlrllrrrl : start.l.l.r.l.r.r.r.r.l.r.l.r.l.r.l.r.l.l.r.r.r.l.ok := by
  apply Work.checked _ 0x6cd9b0d9ab50cd9b1b361366cd86cd5a866cd8d9b08d59ab1ccb53996a1acd6356a6ad41b1ad359ac35a6b35826acd63996a6cb50d66b1ab535a83635a6b35a1ad359ac10d9ad1b2da16d8d6c26cd68d96b42e6c6b611ad35a356a6ad4359ac6b4d68335a6cd86cd66b0635a6b46ad35686b358d69ad066cd9b0d9acd60c0
  decide +kernel
