module

public import PeakReview.Proofs.MixM4.Part0126

/-! Mixed root 4, leaves 2492335 through 2511849 of the proposed subdivision.
The unsigned trace checks both children even if an earlier guard could have closed their parent. -/

@[expose] public section

namespace StatePeaks.Proof.Mesh.Fast.M4

set_option maxHeartbeats 40000000
set_option maxRecDepth 32768

theorem part_lrrrrlrllllrlrlrrl : start.l.r.r.r.r.l.r.l.l.l.l.r.l.r.l.r.r.l.ok := by
  apply Work.checked _ 0x6b5b2396cd9839d1ae35b30366c6d83671ba8e1b8e0db26d8c74d6c3c1b36366c366e31ad8e606cd9b4366c1ad6cc396cd983746b5ccc0e6c6d80db8c74d1ba386cf0d9b30db31b4d81b36356a72b94366e06b935a8d6cc6ce706d4d6cd0369ad395a1b35b01e8ccd6c7274d6c1e8c35a72e46b4e8d9c4d9b1ad3681b369ae40e66ce31cdb186d8d9ac39b606cf4359ce3436c66cd8c6cd6c606cd5a74ce50d9b600
  decide +kernel

theorem part_lrrrrlrllllrlrlrrr : start.l.r.r.r.r.l.r.l.l.l.l.r.l.r.l.r.r.r.ok := by
  apply Work.checked _ 0x6ce6b60f46357351b93a6b6036c6ad395ca1b35b0366c6d4d730e6b6606cd5ad0e6c0d5d35b0dd0d86b4d68d9c7389b366d0366b4d7206d4db1a3a6b61e8356b661b367135b1c8366b4e5a1b36039ad87a1a6cdc4d6c730e9ad87a06d35a369d1cc9b38d69d0366d397207336718d6c74c3a6b61ba0d719d706cd9874cd9b18e6d8c0d6b1ccb94d9c5ce21b359ad01b36366c4d9b358366c6cd686d6c0d6c5b3626cd8d9b11b358d9b136c6cd60371b1b3631b36371b41b1b8e70b5a6b44db1734d9b0873366b18d9b1b630d8d6c6b46cd8c6cd8d6c6b41b00
  decide +kernel

theorem part_lrrrrlrllllrlrlrr : start.l.r.r.r.r.l.r.l.l.l.l.r.l.r.l.r.r.ok :=
  Work.join start.l.r.r.r.r.l.r.l.l.l.l.r.l.r.l.r.r (by decide +kernel) part_lrrrrlrllllrlrlrrl part_lrrrrlrllllrlrlrrr

theorem part_lrrrrlrllllrlrlr : start.l.r.r.r.r.l.r.l.l.l.l.r.l.r.l.r.ok :=
  Work.join start.l.r.r.r.r.l.r.l.l.l.l.r.l.r.l.r (by decide +kernel) part_lrrrrlrllllrlrlrl part_lrrrrlrllllrlrlrr

theorem part_lrrrrlrllllrlrl : start.l.r.r.r.r.l.r.l.l.l.l.r.l.r.l.ok :=
  Work.join start.l.r.r.r.r.l.r.l.l.l.l.r.l.r.l (by decide +kernel) part_lrrrrlrllllrlrll part_lrrrrlrllllrlrlr

theorem part_lrrrrlrllllrlrrl : start.l.r.r.r.r.l.r.l.l.l.l.r.l.r.r.l.ok := by
  apply Work.checked _ 0x1b36a6b0d9b0
  decide +kernel

theorem part_lrrrrlrllllrlrrrl : start.l.r.r.r.r.l.r.l.l.l.l.r.l.r.r.r.l.ok := by
  apply Work.checked _ 0x6cd370d8d69b46d36c0d9b1b60d969ad91b939ad81b3636c3671b606cdc36c0d5cda370d86cda6d0d9b06b6364da6b60e6d878365a6b646b64da68366e1b6035a6b46d386cb69396c8e5c9ae40db1c66d35a36706cd8d86b64da6c8e6d1e0d5ca6b646b5368366e1b606b64db0da70d6c9b51b4da0d9b1b361b366c19b2d9b1365b3621ad9366c6cd83366a6cd9b060738d68dc6d0db1b61b2d91b4db0e5c80
  decide +kernel

theorem part_lrrrrlrllllrlrrrr : start.l.r.r.r.r.l.r.l.l.l.l.r.l.r.r.r.r.ok := by
  apply Work.checked _ 0x6cd8b6536c5b362365b3626cb66c435b26b519ad366cd830dc6c35b26d8d1cdb0dc1b2e5365b235b26b63906cd6b0d9b06e360d9b16cd89b2d9b11b2d9b1356cd886cd8b65366c5b3623596cd89b2d9b106e361b2b65366c5b362366c5b29b362d9b10d96c9b2d91c6cb64d9b1b360d839c6e0365b3626cb66c46b5b135ad06cb5365b362365ad89ad906cd86cad94d9b16cd88d9b16ca6cd8b66c43656e29b362d946ab65366c5b2839c6c1b2d6c4d9b360d6b46d8365b3626b5a46b64db035a366c5b3626cd8b66e11ad8b99b6135b1ad39681b362dc5366c5b8d88d9b16e3626b62e66e106cd80
  decide +kernel

theorem part_lrrrrlrllllrlrrr : start.l.r.r.r.r.l.r.l.l.l.l.r.l.r.r.r.ok :=
  Work.join start.l.r.r.r.r.l.r.l.l.l.l.r.l.r.r.r (by decide +kernel) part_lrrrrlrllllrlrrrl part_lrrrrlrllllrlrrrr

theorem part_lrrrrlrllllrlrr : start.l.r.r.r.r.l.r.l.l.l.l.r.l.r.r.ok :=
  Work.join start.l.r.r.r.r.l.r.l.l.l.l.r.l.r.r (by decide +kernel) part_lrrrrlrllllrlrrl part_lrrrrlrllllrlrrr

theorem part_lrrrrlrllllrlr : start.l.r.r.r.r.l.r.l.l.l.l.r.l.r.ok :=
  Work.join start.l.r.r.r.r.l.r.l.l.l.l.r.l.r (by decide +kernel) part_lrrrrlrllllrlrl part_lrrrrlrllllrlrr

theorem part_lrrrrlrllllrl : start.l.r.r.r.r.l.r.l.l.l.l.r.l.ok :=
  Work.join start.l.r.r.r.r.l.r.l.l.l.l.r.l (by decide +kernel) part_lrrrrlrllllrll part_lrrrrlrllllrlr

theorem part_lrrrrlrllllrrll : start.l.r.r.r.r.l.r.l.l.l.l.r.r.l.l.ok := by
  apply Work.checked _ 0x1ad3663666e0d5ad1ad36836c6c3746ada1b3741b3835736370f186cd6c36c1b4d9b0d9b1b8356d1ad366836c6c0da6d19cb6a4e5b48da6d039b1c69ad9369b60d9b61b81b359ad0d9b06b5368db1a737035c6d1cb53720d9b1b606b64da366c9c365b89b3472dc4e6c0d9b61b86e31ad367360db1a736c06cd8db01cda35c8e70d5ab46acd5a1b52d5cb447368d720369b46b8da1ce369b41cc6ce70ec391ad36c68d69b36c0e5a9b1cd39a0d9c369ab5a1d4d5b41c86ccd69ad1b06b4e5b2396c9b634356b946b4e5a0db1b8369b46bc35b074e8d6c6d06d8d839b61e1b1ad936c6cd836c6cd8736c06cd6c39b06cb4d68d6c9b636c0d69cd1ad35b20db1b0369b469cb6a4e5b48d69b4039b1b0
  decide +kernel

theorem part_lrrrrlrllllrrlrl : start.l.r.r.r.r.l.r.l.l.l.l.r.r.l.r.l.ok := by
  apply Work.checked _ 0x1b36370
  decide +kernel

theorem part_lrrrrlrllllrrlrrl : start.l.r.r.r.r.l.r.l.l.l.l.r.r.l.r.r.l.ok := by
  apply Work.checked _ 0x6b4d6c68db1b361b36c0d729d346b4d6c836c6c35a6b46cb4d6c86ab68da35e26c6d06d8d839b19a6cd8d9b0db1b60da6d87381b370db06b4db1ad836c6cd87360e729cc6cb4d9b1b36036c6c0d9b1a6d4d6b0e5d2371ad035b1b361b36c1cda3706cb94d6c8d6a6d366c06cd8dc1b361b2d9366c68db1b361cdb035d29b2d1b2db135b20d9b46d839c1b6366c39b60e6d1e0d5b26cd8d9b06b6366c366b60366c6c3670d9b1b361b6366c1b635b0e6c1b2e5365b2365b26cd8d9b01b370db06cd80
  decide +kernel

theorem part_lrrrrlrllllrrlrrr : start.l.r.r.r.r.l.r.l.l.l.l.r.r.l.r.r.r.ok := by
  apply Work.checked _ 0x1b36c39b0e6c70d6c9b36346d8d366d80d9b1b60d9b0d69b36c1b36c39b06b94d68d6c9b6341cd8dc1cc366c5b3626cb9b11b62d9b1396c86cd8d9b0d9b1b360cd9b1b361b6366c186cd86cdb0e6c39b1b835a6cd8d1b36366c366d80e6c6e0e70366c5b3626d8b66c46b62d9b1365b3621b36364d9b1b360cd9b16cd89ad8b66c41b361ad935b1b360cd9b16ca6cd8b66c4365b26b6466cb64d9b1b360e0d9b06cb66c4d6c8d96d89ae4366c5b3626cb66c46d8b66c4d96d88368d9b16cd89b62d9b11ad8b66c4d96d886cd8b65366c5b362366c5b3626cd8b66c41b40
  decide +kernel

theorem part_lrrrrlrllllrrlrr : start.l.r.r.r.r.l.r.l.l.l.l.r.r.l.r.r.ok :=
  Work.join start.l.r.r.r.r.l.r.l.l.l.l.r.r.l.r.r (by decide +kernel) part_lrrrrlrllllrrlrrl part_lrrrrlrllllrrlrrr

theorem part_lrrrrlrllllrrlr : start.l.r.r.r.r.l.r.l.l.l.l.r.r.l.r.ok :=
  Work.join start.l.r.r.r.r.l.r.l.l.l.l.r.r.l.r (by decide +kernel) part_lrrrrlrllllrrlrl part_lrrrrlrllllrrlrr

theorem part_lrrrrlrllllrrl : start.l.r.r.r.r.l.r.l.l.l.l.r.r.l.ok :=
  Work.join start.l.r.r.r.r.l.r.l.l.l.l.r.r.l (by decide +kernel) part_lrrrrlrllllrrll part_lrrrrlrllllrrlr

theorem part_lrrrrlrllllrrrl : start.l.r.r.r.r.l.r.l.l.l.l.r.r.r.l.ok := by
  apply Work.checked _ 0x1d8ec398ba6b61b686ce1d8ec390db46b61b8d6d073636c1b38dc70dc706ce6d839b61c356b51b536c60d9b46d83746b61b8db41b63700d96e38e4d86cdc3b0d9c36636a6ad68736cd06e361b370ec39c035732d1cccd726b47306ad5a359b38b40db1b0
  decide +kernel

theorem part_lrrrrlrllllrrrr : start.l.r.r.r.r.l.r.l.l.l.l.r.r.r.r.ok := by
  apply Work.checked _ 0x72d368da736c0d5ad1ad35a0db1b0dd1ada1b366d06e383c666d39b60e6d1c1b35b0e6c1ad368db1a7360d5ad1cb4dc836c6c0da6d1a72d93972369b40dc666d936639b4781b35a6b4366c1cb4dc8db1a736c0d71b472d3720d9b1b606b64d68d9b26d8365b3626d91ad936720e6d86e1b1ad936c68da6cd873681b36c39b01ad8d68d9b436a5acd5a86d2dac472da35c80da6c6b6368738da6c1c9b39c3b0e46b4e68e5a6d0d572d46b539a0d9c369b46b6368738da9b41cc1acd69b46c1b38db0d69b435b1b46ce36836c6c369b46b635b0738da6d06d8d8369a73686e31ad36c8da736c06cd8db06b4e5a396c9b90d5ad1ad396836c6c0d9c69cb935c8d69b4039b1b0
  decide +kernel

theorem part_lrrrrlrllllrrr : start.l.r.r.r.r.l.r.l.l.l.l.r.r.r.ok :=
  Work.join start.l.r.r.r.r.l.r.l.l.l.l.r.r.r (by decide +kernel) part_lrrrrlrllllrrrl part_lrrrrlrllllrrrr

theorem part_lrrrrlrllllrr : start.l.r.r.r.r.l.r.l.l.l.l.r.r.ok :=
  Work.join start.l.r.r.r.r.l.r.l.l.l.l.r.r (by decide +kernel) part_lrrrrlrllllrrl part_lrrrrlrllllrrr

theorem part_lrrrrlrllllr : start.l.r.r.r.r.l.r.l.l.l.l.r.ok :=
  Work.join start.l.r.r.r.r.l.r.l.l.l.l.r (by decide +kernel) part_lrrrrlrllllrl part_lrrrrlrllllrr

theorem part_lrrrrlrllll : start.l.r.r.r.r.l.r.l.l.l.l.ok :=
  Work.join start.l.r.r.r.r.l.r.l.l.l.l (by decide +kernel) part_lrrrrlrlllll part_lrrrrlrllllr

theorem part_lrrrrlrlllr : start.l.r.r.r.r.l.r.l.l.l.r.ok := by
  apply Work.checked _ 0x6d8f60e9d83744f5c38f61f03a7a18d6adc718766c3c8ece9ad81d9b0077272c739979207b1d1ba1b1e5a6c79397380ecd9b03b3399d36c1d370c1d99e4d74c035b39e0d86cf46c1d35d2f0d00f8b36397673838766c3a3b3987b001d975cc3ad835b31ae60dd1e03acdb1b1ec3874e3a40dcdb0e31aec7b06d8ec1d2dc00
  decide +kernel

theorem part_lrrrrlrlll : start.l.r.r.r.r.l.r.l.l.l.ok :=
  Work.join start.l.r.r.r.r.l.r.l.l.l (by decide +kernel) part_lrrrrlrllll part_lrrrrlrlllr

theorem part_lrrrrlrllrlllll : start.l.r.r.r.r.l.r.l.l.r.l.l.l.l.l.ok := by
  apply Work.checked _ 0x6e363636731b360d933669cda1b8d86b4d68da7341b38635b26b646b4d686cce6d0b5b26b419b62d4d96cd88d96b626b690d69b6345b4d9b608c369b47386b4d68d9b066b4d6c8d69ad0d9b16b4d6c831b4da3670d69ad1b4da0cd6c9ad91ae4d686cb4d6d235b26b6418366d86ce1b4da366c1b31ad35a367360da6c71ad35a0d9c1b8d8d8d9a6cda1b6360d98db1a6cd6c1b63706b5368d69b4d06cc1b339c6c6cd81b3636366c6c34cd9b1b386d368d9b06cc6366e16b4d686cd8b66c467368dc3670da6d1b36c0d98c0d98
  decide +kernel

theorem part_lrrrrlrllrllllr : start.l.r.r.r.r.l.r.l.l.r.l.l.l.l.r.ok := by
  apply Work.checked _ 0x6e36366c6c335a6d1b361b362e6c46369b46cd86d368b5a46b4d68da6c35a6b46b4da0c3966a6cd8d69b09ad38d4d69ad1b362d903667266cd8d8d6c7360c6c6ccd933366c6c6cd8d9b06986cb394b5a71ca60d4
  decide +kernel

theorem part_lrrrrlrllrllll : start.l.r.r.r.r.l.r.l.l.r.l.l.l.l.ok :=
  Work.join start.l.r.r.r.r.l.r.l.l.r.l.l.l.l (by decide +kernel) part_lrrrrlrllrlllll part_lrrrrlrllrllllr

theorem part_lrrrrlrllrlllr : start.l.r.r.r.r.l.r.l.l.r.l.l.l.r.ok := by
  apply Work.checked _ 0x6ccd98adc6c6cd8d8698d9b1b2d19ccd8d9b1b0d30d65b38e5a272d2d69c6cb843666972d8d689b3392db1b1ad8d846d872cb5a4e0d366c6c6cd8d9b06cc6d368d9b0e6c71b383670733366c730d98da7361b386b4da366c1b381b3366c6cd81b2d9b0d366c6c6cd8db06cc35b3469b3636366c6cd8364366cd3606ccd98d68b666cc6b46366c6cd86cd8d9b066d3638da6d0d99b30e4366cd0d9c6b85b3370e5c8d1b336c6c34d9b1b386cd8d9b06c86cd9b01b30
  decide +kernel

theorem part_lrrrrlrllrlll : start.l.r.r.r.r.l.r.l.l.r.l.l.l.ok :=
  Work.join start.l.r.r.r.r.l.r.l.l.r.l.l.l (by decide +kernel) part_lrrrrlrllrllll part_lrrrrlrllrlllr

theorem part_lrrrrlrllrllrlll : start.l.r.r.r.r.l.r.l.l.r.l.l.r.l.l.l.ok := by
  apply Work.checked _ 0x72
  decide +kernel

theorem part_lrrrrlrllrllrllrl : start.l.r.r.r.r.l.r.l.l.r.l.l.r.l.l.r.l.ok := by
  apply Work.checked _ 0x1ad35a8d5a9b50d9ac6cd68336c71b4d68e1b336618e5b27398734e706ad4d96b235a9ae41a6cb54e99b62399b29d398359ccb646ad365ac8390d9b36360d6a6b46b4d686b35a8d69b41a6b5368e35a9ad0db1c6cd68e0e46b4db1b360d9b61b60dc9b46d360e4d729cd1ad35b1a1b2d5399b30e6a73606cc1ccd9b1cd80
  decide +kernel

theorem part_lrrrrlrllrllrllrr : start.l.r.r.r.r.l.r.l.l.r.l.l.r.l.l.r.r.ok := by
  apply Work.checked _ 0x1ad366c68da69b36c0d5aa7351ad35a0d9c3395ca6b946b4d6a1aad4e56a8e56a9ae506ce18d6c6cd86d35b07368dc1ae539b235a6d8d9b01b8e1b1ad9366c6cd836c6cd86cdb0395d29d3946b94d9b1b20e6c6c360d9b61cd86ce1ad35a369cda06ce19ad36c68d9b61cd835ca6b46b4d6836c6c361cda370d9c35a6d8d9b06cdb0e6c0d98e35b1b361b4d6c1cda3706b94d6c8d69b6366c06d8d86c0
  decide +kernel

theorem part_lrrrrlrllrllrllr : start.l.r.r.r.r.l.r.l.l.r.l.l.r.l.l.r.ok :=
  Work.join start.l.r.r.r.r.l.r.l.l.r.l.l.r.l.l.r (by decide +kernel) part_lrrrrlrllrllrllrl part_lrrrrlrllrllrllrr

theorem part_lrrrrlrllrllrll : start.l.r.r.r.r.l.r.l.l.r.l.l.r.l.l.ok :=
  Work.join start.l.r.r.r.r.l.r.l.l.r.l.l.r.l.l (by decide +kernel) part_lrrrrlrllrllrlll part_lrrrrlrllrllrllr

theorem part_lrrrrlrllrllrlr : start.l.r.r.r.r.l.r.l.l.r.l.l.r.l.r.ok := by
  apply Work.checked _ 0x736370d9c35a6d1ccdb039336c69b36c1cd8dc1ad4e68d69b4d06cc63671a6d36c39b4366c1cb64d686d35b0e6d0dc6c35a9b36346d8d366d80d98c3666c6cd8d9b0699b6370d98da6d1b3703931ad35a369b0db1b85ad35a0ce5b49ad91ae4d686d366d82e6c6e11836a6d1b4d86b35a35a6d0699ab536a35a9b4366b46b4d6a0d31b634da6d839b46e0da7386d360d9939a9ce1ad8d369ad81ad536730da9cd41b261b363670da6d1b60d3369b46cdc1ad368da6d0726371b1cc6d366366c1a66d34e6d0dc6c35a9b46d3660d93034
  decide +kernel

theorem part_lrrrrlrllrllrl : start.l.r.r.r.r.l.r.l.l.r.l.l.r.l.ok :=
  Work.join start.l.r.r.r.r.l.r.l.l.r.l.l.r.l (by decide +kernel) part_lrrrrlrllrllrll part_lrrrrlrllrllrlr

theorem part_lrrrrlrllrllrrl : start.l.r.r.r.r.l.r.l.l.r.l.l.r.r.l.ok := by
  apply Work.checked _ 0x738cda6c70d99b30cd99ada31ccd98635a9b46b4da1acd68d69b41a6ad4d5aa356a9ae50d6b1ad356a0d0d9b33435a6b46d361b35a366d0726b5368e369b1c3719b630e46d366366c369b1b3660d98d6a6b46b4d686ad4da8d6a6b41b306cd9b1cc0d9cc6b616ce63a26b6366b0d9b0b666cc6cd846b61ccd98d9a2d99b31b344d9ad1b4da1b6366c19b339b1c3666cc30d6cc0c
  decide +kernel

theorem part_lrrrrlrllrllrrr : start.l.r.r.r.r.l.r.l.l.r.l.l.r.r.r.ok := by
  apply Work.checked _ 0x6d368d9b0d9b1b360cd9b19ad35a1b33661a366d86cd86cd8d9b41a6b4da366cc35a6d1b4d834366cd839b1b1b36361a66cd8d9b0d9b46cd83931b38d8d9b1b834cd9b86ce1b4da366c1b260d9b61ce172d935a26cda366c36c6d82d9ac6cd686cdb046b986d8e6c3670b666c9ad1366c6cd86d8d85b368d9b0db1b360c366c0c
  decide +kernel

theorem part_lrrrrlrllrllrr : start.l.r.r.r.r.l.r.l.l.r.l.l.r.r.ok :=
  Work.join start.l.r.r.r.r.l.r.l.l.r.l.l.r.r (by decide +kernel) part_lrrrrlrllrllrrl part_lrrrrlrllrllrrr

theorem part_lrrrrlrllrllr : start.l.r.r.r.r.l.r.l.l.r.l.l.r.ok :=
  Work.join start.l.r.r.r.r.l.r.l.l.r.l.l.r (by decide +kernel) part_lrrrrlrllrllrl part_lrrrrlrllrllrr

theorem part_lrrrrlrllrll : start.l.r.r.r.r.l.r.l.l.r.l.l.ok :=
  Work.join start.l.r.r.r.r.l.r.l.l.r.l.l (by decide +kernel) part_lrrrrlrllrlll part_lrrrrlrllrllr

theorem part_lrrrrlrllrlrlll : start.l.r.r.r.r.l.r.l.l.r.l.r.l.l.l.ok := by
  apply Work.checked _ 0x1ad935b235a6d0d69ad91ad935a0b6c5a9b2d9b11b2d4d6d21ab535b16a35a9b2d9b104d726c6cc6b64d7235a6c172d6c4d7235c9b0db16a6cb5b11cb5b135a08da66c6b4da36985ada4d68da70d6a6b691ad36826cd8d8d996c8d996c9ae4d8b990366cc5ad35b21b4d8b66c45ad369a39b46d835a9ad46d3683926cb4d96c8d6c9ae4366cd6c16ad35b20b56a6b62d46b5365ad886b535a2d69b4d111ad35a369b435a6b46d35a0b5a9b2d46b4d686d368b5a6b4135a6d1cc6b4d7235a6c172d35c8d69b0d6a6cb46b4d6820c
  decide +kernel

theorem part_lrrrrlrllrlrllr : start.l.r.r.r.r.l.r.l.l.r.l.r.l.l.r.ok := by
  apply Work.checked _ 0x1b2d9b0db16c8da6d1b386b4d68da6d04d9b1b1b38b66c1ad4d8d9b0d69b45b4c8366c6cb46cb63996c86ccd9b0d9b1b2d80d9b1b86cd8db05ad35a369b4366c5b4d6826d368d9b0da6b46cda0b5a6b46b4da1ad35b235a6b411b363670b66d1b1b368db04d969b62d1b4cd8d69b46cc20c
  decide +kernel

theorem part_lrrrrlrllrlrll : start.l.r.r.r.r.l.r.l.l.r.l.r.l.l.ok :=
  Work.join start.l.r.r.r.r.l.r.l.l.r.l.r.l.l (by decide +kernel) part_lrrrrlrllrlrlll part_lrrrrlrllrlrllr

theorem part_lrrrrlrllrlrlr : start.l.r.r.r.r.l.r.l.l.r.l.r.l.r.ok := by
  apply Work.checked _ 0x6cd8d9b0b69b46c6d368e704d96e1b2d91b4d8d8da6d1cc2366c72d1b36366c26cd8d9b0d9b1b1b2d90366c6cb916cd8b64d9b16c89b36371b0b69b46cd86cd8b64473398b66c6cd84d9c6cc5b36366c20d98d69ad91ad3686cd8b5a6b419ad35a2d6a6cb66c435a6b45b4da231ad935a369b435a6b646b4da0cda5a9b2d9b11b2d6c4d6c86ad4da5a8d96a6ad6c4186d3636369b4738335a9ad91ad35a1ad4d68d69ad906369c6c6d363616b64d6c8db1b0d69ad91ad935a086cd8d8d9b1b360d98da6d1b3706d3638da6d06e383671a6cd8d9c1c9b34d9b436c6c35a6b46d3983660d9b360da6d1ce1cd8b645b4d8b5a6b4369b45b36231b4da39c369b46cd8335a6b46b4d6c86d362d69ad0606d30
  decide +kernel

theorem part_lrrrrlrllrlrl : start.l.r.r.r.r.l.r.l.l.r.l.r.l.ok :=
  Work.join start.l.r.r.r.r.l.r.l.l.r.l.r.l (by decide +kernel) part_lrrrrlrllrlrll part_lrrrrlrllrlrlr

theorem part_lrrrrlrllrlrrlll : start.l.r.r.r.r.l.r.l.l.r.l.r.r.l.l.l.ok := by
  apply Work.checked _ 0x1b638
  decide +kernel

theorem part_lrrrrlrllrlrrllrl : start.l.r.r.r.r.l.r.l.l.r.l.r.r.l.l.r.l.ok := by
  apply Work.checked _ 0x6d8d9b0d9b60e6c6e0d6a6b46d8d369ad80d9c335b26b6366c1b4d9b0d9b606ae535ca35a6cd8d06d8d86366d86e1b386cd8d936c6cd8369ad873681b319b36366c369b360d9ad86d8365ca6cd8d91b36364d6c6cd80dc70c369a73685ada4d6c86b4da6cd82d99cda119ad8d366b60e6d1b835a9ad46b4da6cd80dc70c72db135b235b26b43696cd89b2db11ada4d6c8335b16cd89b4b66c46d2d9b1365ad886b64d6c6cd82d6c69b35b0460
  decide +kernel

theorem part_lrrrrlrllrlrrllrr : start.l.r.r.r.r.l.r.l.l.r.l.r.r.l.l.r.r.ok := by
  apply Work.checked _ 0x1b62d9b1365b62365ad89ad90d9b1a6d366c16d2d9b135b620cd9b1a6d8d9b066cd8b66c4db16cd886ad9366c68cd6c9ad8d9b0618e5b626b645ab65356a1b4b66c4d96d88b96d89ad911b62d9b1365b62365ad89ad90d9b16cd89ad8b66c46b62d9b1365b3620c35b26b45ab535b21cb5b135b22d6c9ad11b62d9b1365ad88d96b626b64366c5b29b62d9b11b4b66c4d96b620c6b535a35a6d0d6c9ad16ad4d6c83656d8a72b651b2d94d6c86d2d9b1365b622e5b626b6440
  decide +kernel

theorem part_lrrrrlrllrlrrllr : start.l.r.r.r.r.l.r.l.l.r.l.r.r.l.l.r.ok :=
  Work.join start.l.r.r.r.r.l.r.l.l.r.l.r.r.l.l.r (by decide +kernel) part_lrrrrlrllrlrrllrl part_lrrrrlrllrlrrllrr

theorem part_lrrrrlrllrlrrll : start.l.r.r.r.r.l.r.l.l.r.l.r.r.l.l.ok :=
  Work.join start.l.r.r.r.r.l.r.l.l.r.l.r.r.l.l (by decide +kernel) part_lrrrrlrllrlrrlll part_lrrrrlrllrlrrllr

theorem part_lrrrrlrllrlrrlr : start.l.r.r.r.r.l.r.l.l.r.l.r.r.l.r.ok := by
  apply Work.checked _ 0x6b535a8da6c35c9b45b4d88d6d26b45ad3689b2d6c4d6c8b5b26b44369b46cd86ad4d6a369b41ab535a8d6a6b435b26b45ab5356a0366c6cd86d36366c1ad4d68da6c35a6d16b535a81b36366c366c6cd8369b1b361ad4d68da6d00db1b16b4da1b339b42db1b119b36c36c366c35a6d8d1b339b40e4c6b935a2d5a9ab50e5b49ad916b935a2365ad89ad91ad935a1ad8d9b0d9ad82d9b61cd8461b4d8d8d69b46cd8335b26b46b4da1b336c2d69ad0635a9ad1b361ad368b69b11ad35a2d6a6b50d6c9ae45ad35a2036c70
  decide +kernel

theorem part_lrrrrlrllrlrrl : start.l.r.r.r.r.l.r.l.l.r.l.r.r.l.ok :=
  Work.join start.l.r.r.r.r.l.r.l.l.r.l.r.r.l (by decide +kernel) part_lrrrrlrllrlrrll part_lrrrrlrllrlrrlr

theorem part_lrrrrlrllrlrrrl : start.l.r.r.r.r.l.r.l.l.r.l.r.r.r.l.ok := by
  apply Work.checked _ 0x6cdb0e6c3670d69ad1b34e6c0db1b0d9c35a6d346cdb0e6c1ae535a35a6d0736361cc39b1b8731ad8d366b60d9b46d81b6361b1b4d6c366c39b1b835a6b46b634d9b6039b1b0d9c0d96b626b646b64d6a1b4d9b0b66d846c6d34d9b436c70d6c9ad1ad366d039b1b0d86b64d6a35a6d0d96b626b646b64d683635b16a6cb66c46cb66c4d6b621ad4db1b360cdb16a6cb66c41b035a6b46d36686b5368d69ad06cc72d3723635ca6b4356d471ad4dc8e0d9c1cda370d8d69b35b07368db039b1b0d69ad1b4d9b606b6539a35a6b41b8d81b339c6b46cd81b8e34da6c6cd836c6c35a9b4734db06e4e3635a6d06d8d835b38d1b36361b36c39b0e635a6d346cd39b036c6c0d9c6c6cd8d68e71ad00db1b0
  decide +kernel

theorem part_lrrrrlrllrlrrrr : start.l.r.r.r.r.l.r.l.l.r.l.r.r.r.r.ok := by
  apply Work.checked _ 0x6b5368da6c366d16cd88cda6cd85b63709b4da2d9b6118da6c731ad9368da6c19cb6c4d6c8d6c9b43669b36c16b64d6c830e66c6cd8d866b4da369b0d69ad46d36831b36366c3996cd8369b16d3686b9368b69b10366c6c6cd8d9b07266d366366c35a6b46d360d9c31b3636367361b360e4cd9b1b61b386b4d68d9cd81b3186ccd9b1b0ccd9b1b1b36366c1c98da6c6c6cd8b67066cdc2da6d0d9b616cd88c0dc70
  decide +kernel

theorem part_lrrrrlrllrlrrr : start.l.r.r.r.r.l.r.l.l.r.l.r.r.r.ok :=
  Work.join start.l.r.r.r.r.l.r.l.l.r.l.r.r.r (by decide +kernel) part_lrrrrlrllrlrrrl part_lrrrrlrllrlrrrr

theorem part_lrrrrlrllrlrr : start.l.r.r.r.r.l.r.l.l.r.l.r.r.ok :=
  Work.join start.l.r.r.r.r.l.r.l.l.r.l.r.r (by decide +kernel) part_lrrrrlrllrlrrl part_lrrrrlrllrlrrr

theorem part_lrrrrlrllrlr : start.l.r.r.r.r.l.r.l.l.r.l.r.ok :=
  Work.join start.l.r.r.r.r.l.r.l.l.r.l.r (by decide +kernel) part_lrrrrlrllrlrl part_lrrrrlrllrlrr

theorem part_lrrrrlrllrl : start.l.r.r.r.r.l.r.l.l.r.l.ok :=
  Work.join start.l.r.r.r.r.l.r.l.l.r.l (by decide +kernel) part_lrrrrlrllrll part_lrrrrlrllrlr

theorem part_lrrrrlrllrr : start.l.r.r.r.r.l.r.l.l.r.r.ok := by
  apply Work.checked _ 0x6ec92dd4666ccd9b1b0d9b1b1db0ec0dccc6ad9b1e3036d91c1ad98d78c3a760dd1c3b68d6c371b81d9c6e381d9ba1a6ae70d9b03b935a371b980765b6360ecce6c0de331b3396c6cc01f466356b66e1a3999a74e39c366e80e9b74660dd460736ec8e30e0
  decide +kernel

theorem part_lrrrrlrllr : start.l.r.r.r.r.l.r.l.l.r.ok :=
  Work.join start.l.r.r.r.r.l.r.l.l.r (by decide +kernel) part_lrrrrlrllrl part_lrrrrlrllrr

theorem part_lrrrrlrll : start.l.r.r.r.r.l.r.l.l.ok :=
  Work.join start.l.r.r.r.r.l.r.l.l (by decide +kernel) part_lrrrrlrlll part_lrrrrlrllr
