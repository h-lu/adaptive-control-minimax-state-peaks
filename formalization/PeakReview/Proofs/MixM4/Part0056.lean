module

public import PeakReview.Proofs.MixM4.Part0055

/-! Mixed root 4, leaves 1099884 through 1119763 of the proposed subdivision.
The unsigned trace checks both children even if an earlier guard could have closed their parent. -/

@[expose] public section

namespace StatePeaks.Proof.Mesh.Fast.M4

set_option maxHeartbeats 40000000
set_option maxRecDepth 32768

theorem part_llrlrrrlrrlrrlrrrrrlrrrlrlrl : start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.r.r.r.r.r.l.r.r.r.l.r.l.r.l.ok := by
  apply Work.checked _ 0x1d94d731ad835ad35a366c6d8d835a66cd8d8356ca6ad0db346d86c235c6e36399a6ce381ccd98d9cc399b31b3a7016d96c8da6cd8d68d9b1b0359b2d91ada6366c6cd86cd8d809b99c8e669ce39c1b8cd9371c6e380b9b34d9a11acd9b0d69b98d836d0e59b1d0d99b31ad36365a1b336631ad9a359b1ad3660d5b346c1cda39ad0e6c736c06cd35a6a36c6c6ce366c366c6c0d9a66d8d8dc0d69b33646b4d9a0390
  decide +kernel

theorem part_llrlrrrlrrlrrlrrrrrlrrrlrlrr : start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.r.r.r.r.r.l.r.r.r.l.r.l.r.r.ok := by
  apply Work.checked _ 0x1d62d366c6cd86cd8dc366c1b1ab4d5a23a66b4e86ce9d036c71b31b66c3636cd86c36b46db1b606cdb0366c6cd86d9b0db030d9b1ad1d339c3731b9c06ce67272e606b358d8dccd06cd8d9b0d9c6cd8399d1b386ccd86cd8d9b0d9b1b603666cd1b36366c1ccd36668e6731b635a371b600d6731b36706cd8e6366c6d876381b358d9b360d69ad1b36371b00736a37506cdb386d9b068e59b361cb98db31b0366c6ce59b36036cd86c78db06d9b0d89b2d9ad0d97236b47360d96cd686cb6461b3636366c35a69b2d0d9b1b1b3618d9b1b31b36366c1ad35b0d6a6cd81b36366c366c6cd8381b3636c70d9b18d66c7363b06cb3630db1a6b4d1b634c6d9b0db0d69b361b366c0db361b61b00d6c6b40
  decide +kernel

theorem part_llrlrrrlrrlrrlrrrrrlrrrlrlr : start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.r.r.r.r.r.l.r.r.r.l.r.l.r.ok :=
  Work.join start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.r.r.r.r.r.l.r.r.r.l.r.l.r (by decide +kernel) part_llrlrrrlrrlrrlrrrrrlrrrlrlrl part_llrlrrrlrrlrrlrrrrrlrrrlrlrr

theorem part_llrlrrrlrrlrrlrrrrrlrrrlrl : start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.r.r.r.r.r.l.r.r.r.l.r.l.ok :=
  Work.join start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.r.r.r.r.r.l.r.r.r.l.r.l (by decide +kernel) part_llrlrrrlrrlrrlrrrrrlrrrlrll part_llrlrrrlrrlrrlrrrrrlrrrlrlr

theorem part_llrlrrrlrrlrrlrrrrrlrrrlrr : start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.r.r.r.r.r.l.r.r.r.l.r.r.ok := by
  apply Work.checked _ 0x1b8b66d0d635cdb0b711ad8db035a72d1ad35a1ad35a369ad06da6c3b0d9b1b361b36366c0b6cc6cd8db1c7306d8d6c6cd8d9b0136cd361b36366c366c6cd81763666cc6cd366c08366c6cd9a61b36366c1b2d9b0e61b35b348d5b66c0d9b46ad83696ce6689b4b5a6ccd9846e4d9a5cd6886d396cd9a2366e403a6db1d06cb66d0d63b1b3366c19b66b09d306cd8d8dc39c6e0d9b1ad86cd8db06e2d9b0d80
  decide +kernel

theorem part_llrlrrrlrrlrrlrrrrrlrrrlr : start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.r.r.r.r.r.l.r.r.r.l.r.ok :=
  Work.join start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.r.r.r.r.r.l.r.r.r.l.r (by decide +kernel) part_llrlrrrlrrlrrlrrrrrlrrrlrl part_llrlrrrlrrlrrlrrrrrlrrrlrr

theorem part_llrlrrrlrrlrrlrrrrrlrrrl : start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.r.r.r.r.r.l.r.r.r.l.ok :=
  Work.join start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.r.r.r.r.r.l.r.r.r.l (by decide +kernel) part_llrlrrrlrrlrrlrrrrrlrrrll part_llrlrrrlrrlrrlrrrrrlrrrlr

theorem part_llrlrrrlrrlrrlrrrrrlrrrrllll : start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.r.r.r.r.r.l.r.r.r.r.l.l.l.l.ok := by
  apply Work.checked _ 0x6cdb2366cd86d6c0d9b46ccdb36035cc9b646b66c4d9b306b4da35b26d9035b1b4369ab6c46cd9a6d86a86cda366c1b2b54db1c57638a37386c66d9b0d8c6b635a3356b4d686b460d69aad46cd8b66c4d66c5acd881b3a70d6c0d6b4d68d86da61ad6c8db36381b358d9ac366c6cd606ce1b362d9cc4d9ac6c8d5a6b46cd89b35b1ad9035b626cd8b646ad9369b3620e9c5d326cba711ad35a3366c72d84e719b36365b0c1ab5355a8d9b16b63a26cb5b1b51035cc6d80
  decide +kernel

theorem part_llrlrrrlrrlrrlrrrrrlrrrrlllr : start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.r.r.r.r.r.l.r.r.r.r.l.l.l.r.ok := by
  apply Work.checked _ 0x6d35a3666d9b0366d1b360d9ac6cb535a86cd8d69ad035b49ad9b11b4d5b21b4d6d2366d06b358d56a732b54366c6b4d5a80d6b646da61acd68d6b41b36366b43671b3606b6c4d9b172366c5b626cd0d6ce626b646b6c4da5c8366b1ccb5365a86cd8d5a6ad00e5b64e87b1c0
  decide +kernel

theorem part_llrlrrrlrrlrrlrrrrrlrrrrlll : start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.r.r.r.r.r.l.r.r.r.r.l.l.l.ok :=
  Work.join start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.r.r.r.r.r.l.r.r.r.r.l.l.l (by decide +kernel) part_llrlrrrlrrlrrlrrrrrlrrrrllll part_llrlrrrlrrlrrlrrrrrlrrrrlllr

theorem part_llrlrrrlrrlrrlrrrrrlrrrrllrll : start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.r.r.r.r.r.l.r.r.r.r.l.l.r.l.l.ok := by
  apply Work.checked _ 0x1ad9b1b0d9b1b361b36367035ad368d86cd8d9b0d9b1b36035ad35a361b38d9c3671b381ada6c6c366c6cd86cd8d9b00d9c35b1ad91cdc26d8d7326b41acd9a35cc9ad0e6ae65a06cd8b66d361359ad1b62365b1ad86ce626d35cc9ae6406cd8b66c6d84d96ada235a6b61c6b366c26ce36a439c5e4e26cba9c46b4d68cd9cc6cb613666cd356c2074e0
  decide +kernel

theorem part_llrlrrrlrrlrrlrrrrrlrrrrllrlr : start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.r.r.r.r.r.l.r.r.r.r.l.l.r.l.r.ok := by
  apply Work.checked _ 0x6d366c4dab4d6a0d9b3635b06d9b0365c9b366c46cd69ac36b35a035b389b3646b6369b1cc366ce606b64db2366ce31b366035cc6d8366c5ab6636746ce09b2d8d6c8da6b35a11b62e98d73839ad13666cd86b664d681b2d9ccd84d9b16d366c6b08d6d49b3635b0e673106cb64d96c8cd96c9cb644d96c9b2d919b2d9365b223a746d3a1ccba741ce1ad35a35a6b4366c5ad35a09cce98d9730e7835a6b46b4d686ce2d69ad0436c715d8e29cd8db0adb1d851b2e9c35a34d96b4d686b51365b1b2d91c9b2d69ad0d96ce2301ae635a0
  decide +kernel

theorem part_llrlrrrlrrlrrlrrrrrlrrrrllrl : start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.r.r.r.r.r.l.r.r.r.r.l.l.r.l.ok :=
  Work.join start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.r.r.r.r.r.l.r.r.r.r.l.l.r.l (by decide +kernel) part_llrlrrrlrrlrrlrrrrrlrrrrllrll part_llrlrrrlrrlrrlrrrrrlrrrrllrlr

theorem part_llrlrrrlrrlrrlrrrrrlrrrrllrr : start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.r.r.r.r.r.l.r.r.r.r.l.l.r.r.ok := by
  apply Work.checked _ 0x6b62e4d9a366b4d686d66b40d726cb46b4db3620d69ad1ab9c4d6c86cd635a9ad40d6c6d0db16cd6366c6cd8272d9b3611b362d6c6ccd984d969ad46ce7086d8b59ac6cce61396cd69b42396cd9b09b362d9b36106ab5355a8e5b26b645ad93c89b2d935b22d6c9b644359ab4732b953b1c573281b3636c0d6b61b6c61cb35b48d6b35a3606cd8d9ac366c6cd607386b66c4da5b23569ad46d89b35b26b40d6cd9c26b646cd8b9b136b1b20d69ad1d3a2ec71365d8e21b363996a6cb5035b1d80
  decide +kernel

theorem part_llrlrrrlrrlrrlrrrrrlrrrrllr : start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.r.r.r.r.r.l.r.r.r.r.l.l.r.ok :=
  Work.join start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.r.r.r.r.r.l.r.r.r.r.l.l.r (by decide +kernel) part_llrlrrrlrrlrrlrrrrrlrrrrllrl part_llrlrrrlrrlrrlrrrrrlrrrrllrr

theorem part_llrlrrrlrrlrrlrrrrrlrrrrll : start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.r.r.r.r.r.l.r.r.r.r.l.l.ok :=
  Work.join start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.r.r.r.r.r.l.r.r.r.r.l.l (by decide +kernel) part_llrlrrrlrrlrrlrrrrrlrrrrlll part_llrlrrrlrrlrrlrrrrrlrrrrllr

theorem part_llrlrrrlrrlrrlrrrrrlrrrrlr : start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.r.r.r.r.r.l.r.r.r.r.l.r.ok := by
  apply Work.checked _ 0x6cd8d9b0d9b1ad82ec9c731b4e8ec61b36366c366c6cd818d66b46b5a1b362d66b41ccd8d9ce0e99b1b3670235a6b46b4da1b362d69ad07638d9b361b366c0b9b366c6b606db04ec71b339c366ce05d8cd9b361b66c086d63a8d6b46d60dc6c5ae4d686e362dc6c40d66cd1b39c366c16d3a398d9d1ce0d9b1b361b366c0c6cd9b0d9b0b99b1d3361b366c366b6046cd8b66c4d6c5b3623b19cc738e61b36366c366c6cd818d5ad1b5a1ad8b6b41b3a70b71b1366ce16ce7080
  decide +kernel

theorem part_llrlrrrlrrlrrlrrrrrlrrrrl : start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.r.r.r.r.r.l.r.r.r.r.l.ok :=
  Work.join start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.r.r.r.r.r.l.r.r.r.r.l (by decide +kernel) part_llrlrrrlrrlrrlrrrrrlrrrrll part_llrlrrrlrrlrrlrrrrrlrrrrlr

theorem part_llrlrrrlrrlrrlrrrrrlrrrrrll : start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.r.r.r.r.r.l.r.r.r.r.r.l.l.ok := by
  apply Work.checked _ 0x1ae6c730ec6726cd8d9b0d9b1b03666cc6b58726cb66c6c396cc391b536a3366c68e719b3630e4d9ab466cd5a8d86d8cd9b1b0720dcb4db1c6cc1b34d9b0d998db1c366c69b8d86ccd986d8ec0d9b1cc6cd8d7386b981b3634d9b1b3607386cd68d8dc6c72d399c8366c6c6cd8d9b035b1d00
  decide +kernel

theorem part_llrlrrrlrrlrrlrrrrrlrrrrrlrl : start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.r.r.r.r.r.l.r.r.r.r.r.l.r.l.ok := by
  apply Work.checked _ 0x1b8d8e36c70d9a5b349b363366c61ccd8e6366c6ce1cc1ad35a3599ad303a66b4e86ce9c0d9b1b61b36361b34d66a36ce1a6d9c360d69ad1b36366c0e9c0d9b1b361d9b0d691b34d8d9b1ccd8dcc06d9b0d8d9b1d6306cd8ce66366c6d85b3635b08d9b1cc6cd8e707336c3670e6366c6cd878e036716c9b38b69c46ccce668d9b19b36366c301cdad0dd06cd56d48d9b38e70dce0d0d9b46cd835a59aca6cd8d9b0b366c6cd146d9b0d8e70db361b1365ad35a1b2e46d8ec1b2d69ad0d96c886b4d995b328d9b1a6cd89cb3639359b180d9ad3a1b3a700
  decide +kernel

theorem part_llrlrrrlrrlrrlrrrrrlrrrrrlrr : start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.r.r.r.r.r.l.r.r.r.r.r.l.r.r.ok := by
  apply Work.checked _ 0x6cd98e8d98d9b1b361d8d9b03666cd8d9b06d9b06cdb360dac1b4d6d88d9ccd8db0d0d9b46cd80d9b2d46c6cd8da1b638d9b1b074e1b3996a36366ab546c36c66cd8d839c1b362d9b136716cd88cd9a5b3626cd2d9b11b360d5b389ab9919b66936cd88d83936717326ce2e711b1b362d69b1366c5ab64d688d86ad3996a36355a9b362d9b11b07380
  decide +kernel

theorem part_llrlrrrlrrlrrlrrrrrlrrrrrlr : start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.r.r.r.r.r.l.r.r.r.r.r.l.r.ok :=
  Work.join start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.r.r.r.r.r.l.r.r.r.r.r.l.r (by decide +kernel) part_llrlrrrlrrlrrlrrrrrlrrrrrlrl part_llrlrrrlrrlrrlrrrrrlrrrrrlrr

theorem part_llrlrrrlrrlrrlrrrrrlrrrrrl : start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.r.r.r.r.r.l.r.r.r.r.r.l.ok :=
  Work.join start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.r.r.r.r.r.l.r.r.r.r.r.l (by decide +kernel) part_llrlrrrlrrlrrlrrrrrlrrrrrll part_llrlrrrlrrlrrlrrrrrlrrrrrlr

theorem part_llrlrrrlrrlrrlrrrrrlrrrrrr : start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.r.r.r.r.r.l.r.r.r.r.r.r.ok := by
  apply Work.checked _ 0x1ce33b18d9b1b1b360e4d9b1b6cd81b36361b35a35a9ad90db1ad41b63a0e99d386cd8d9b0d9c6cd819b4db236cd878366d1b3b0369b1b4da1b36369b03a60e6cd986e1b68c726db360e366359ab64735a1ad4da0d6c741cdb30b673139b6616ce6236cd8761da386cdb436b1d81b4d8db46e0da6c6d3701d380d6b1c9cb4db1b0ec7073398e66c6d83366c6db06cd8d86b6369b0d9b360721b936ca6d8e0dd1b1b316db0e366366c6c6cd8d83a40
  decide +kernel

theorem part_llrlrrrlrrlrrlrrrrrlrrrrr : start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.r.r.r.r.r.l.r.r.r.r.r.ok :=
  Work.join start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.r.r.r.r.r.l.r.r.r.r.r (by decide +kernel) part_llrlrrrlrrlrrlrrrrrlrrrrrl part_llrlrrrlrrlrrlrrrrrlrrrrrr

theorem part_llrlrrrlrrlrrlrrrrrlrrrr : start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.r.r.r.r.r.l.r.r.r.r.ok :=
  Work.join start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.r.r.r.r.r.l.r.r.r.r (by decide +kernel) part_llrlrrrlrrlrrlrrrrrlrrrrl part_llrlrrrlrrlrrlrrrrrlrrrrr

theorem part_llrlrrrlrrlrrlrrrrrlrrr : start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.r.r.r.r.r.l.r.r.r.ok :=
  Work.join start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.r.r.r.r.r.l.r.r.r (by decide +kernel) part_llrlrrrlrrlrrlrrrrrlrrrl part_llrlrrrlrrlrrlrrrrrlrrrr

theorem part_llrlrrrlrrlrrlrrrrrlrr : start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.r.r.r.r.r.l.r.r.ok :=
  Work.join start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.r.r.r.r.r.l.r.r (by decide +kernel) part_llrlrrrlrrlrrlrrrrrlrrl part_llrlrrrlrrlrrlrrrrrlrrr

theorem part_llrlrrrlrrlrrlrrrrrlr : start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.r.r.r.r.r.l.r.ok :=
  Work.join start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.r.r.r.r.r.l.r (by decide +kernel) part_llrlrrrlrrlrrlrrrrrlrl part_llrlrrrlrrlrrlrrrrrlrr

theorem part_llrlrrrlrrlrrlrrrrrl : start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.r.r.r.r.r.l.ok :=
  Work.join start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.r.r.r.r.r.l (by decide +kernel) part_llrlrrrlrrlrrlrrrrrll part_llrlrrrlrrlrrlrrrrrlr

theorem part_llrlrrrlrrlrrlrrrrrrl : start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.r.r.r.r.r.r.l.ok := by
  apply Work.checked _ 0x6b4d968da6b6690da6d1b368366b346ce4d99b31b8c1a6b693696cd36621cda336d1a0d969b66c46d693b06b4da36c9d906d2d9a6cd1b6384e96b53988e96b5366c709b362d9b4e10d5b36349ad69a46b59a4d6cd20365b26b46cb64e5b21b2d935c8d97389b2d903635a6b46cd686cda366c1b3639b06b93696cd366c23672d6b10d9ada46cda0d9b1b3686e39c06b4d68d69b66435a6d1b4e8366c6c365b33668d9b1c26b5a6d8c474b669b36361366c5b366c7086ad66a6935b348d6cd26b690736366c366e01b0
  decide +kernel

theorem part_llrlrrrlrrlrrlrrrrrrrll : start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.r.r.r.r.r.r.r.l.l.ok := by
  apply Work.checked _ 0x1b362d9365b362359b16cd89b36c6c435a9b2d1acb4d6cd88366c6cd82d69b3636c174e398e9c74c366c6cd86ce6c09b362d9a6cd1b3670d9b04763a3a70ba66c74cd86cd8d9b0e71b3604db61b16b4d68e71ce1b39821b3662e99b1d3361b39c366c13696cd3668d9b1b3608d6d316cd8d9a371ce1b3609b362d66b1b39c366c106d368d74c9ae990d9b1b4da04
  decide +kernel

theorem part_llrlrrrlrrlrrlrrrrrrrlr : start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.r.r.r.r.r.r.r.l.r.ok := by
  apply Work.checked _ 0x6b66cc4d9b16e48d9b16cd989ad35a366c435b326b51ad93665c839c7386cd82d9a6cc6e39c36616cda3670d9b1b38369b1b4d86cd8d9b026cd8e746c2e9d1d31d3a3986cd8d9b0d9b1b36046b34e71c6c2d9c761b38e1b36366c366c6c13671ce174ce6399cc366c6cd86cd8d9b021ad3662d9c71b638736363704d69b3173398e71cc371b361b3608dac5cb4d9b1a26cd98b999ccc738d9b0d9e041ad5356a8d56d8e29cab66c714366c6d4da81c8
  decide +kernel

theorem part_llrlrrrlrrlrrlrrrrrrrl : start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.r.r.r.r.r.r.r.l.ok :=
  Work.join start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.r.r.r.r.r.r.r.l (by decide +kernel) part_llrlrrrlrrlrrlrrrrrrrll part_llrlrrrlrrlrrlrrrrrrrlr

theorem part_llrlrrrlrrlrrlrrrrrrrrl : start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.r.r.r.r.r.r.r.r.l.ok := by
  apply Work.checked _ 0x6c
  decide +kernel

theorem part_llrlrrrlrrlrrlrrrrrrrrrl : start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.r.r.r.r.r.r.r.r.r.l.ok := by
  apply Work.checked _ 0x6b664d9b168d9b16d26cd9b10d6ca6b46b4d968366c6cd8359ac6d8ec174ce6369d1d30d9b1b3609b398b669b361b63b046d366c6d82e99b1d3361b366c366e04d9b16b4d9a366c6cd821ad63718e9c731ce2e986cd8db0366c6cd399b0db1c0d366cc5d3363a66c366c6cd826d2d66cc6cd8db041b3636a6d4366c6cd80
  decide +kernel

theorem part_llrlrrrlrrlrrlrrrrrrrrrr : start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.r.r.r.r.r.r.r.r.r.r.ok := by
  apply Work.checked _ 0x1ab59b1b8c4d6ce6235b37189b362dcc4356b349ad991ad9a4d9b16c839b1b361b370366c6cd86cd8e6c16d368d9d0d9b46ce0d9b361b3609b36371b0b69d1d31b4e8e986cd6c366c11b34d98d9ce1b360b6747386cd8e706cd8d9b0db1b3604d69ce36174ce63a71cc366c6cd86cd9b021b336636c70e71ce1b9c1cd8f0366c6ce1d3a398e71ce0d9b1cd80d8d69b31738e39c70d9b1b309b4d9c2e66c738d86ce70d9b041ad35a8d5aa6ad94366c6d3680
  decide +kernel

theorem part_llrlrrrlrrlrrlrrrrrrrrr : start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.r.r.r.r.r.r.r.r.r.ok :=
  Work.join start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.r.r.r.r.r.r.r.r.r (by decide +kernel) part_llrlrrrlrrlrrlrrrrrrrrrl part_llrlrrrlrrlrrlrrrrrrrrrr

theorem part_llrlrrrlrrlrrlrrrrrrrr : start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.r.r.r.r.r.r.r.r.ok :=
  Work.join start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.r.r.r.r.r.r.r.r (by decide +kernel) part_llrlrrrlrrlrrlrrrrrrrrl part_llrlrrrlrrlrrlrrrrrrrrr

theorem part_llrlrrrlrrlrrlrrrrrrr : start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.r.r.r.r.r.r.r.ok :=
  Work.join start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.r.r.r.r.r.r.r (by decide +kernel) part_llrlrrrlrrlrrlrrrrrrrl part_llrlrrrlrrlrrlrrrrrrrr

theorem part_llrlrrrlrrlrrlrrrrrr : start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.r.r.r.r.r.r.ok :=
  Work.join start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.r.r.r.r.r.r (by decide +kernel) part_llrlrrrlrrlrrlrrrrrrl part_llrlrrrlrrlrrlrrrrrrr

theorem part_llrlrrrlrrlrrlrrrrr : start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.r.r.r.r.r.ok :=
  Work.join start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.r.r.r.r.r (by decide +kernel) part_llrlrrrlrrlrrlrrrrrl part_llrlrrrlrrlrrlrrrrrr

theorem part_llrlrrrlrrlrrlrrrr : start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.r.r.r.r.ok :=
  Work.join start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.r.r.r.r (by decide +kernel) part_llrlrrrlrrlrrlrrrrl part_llrlrrrlrrlrrlrrrrr

theorem part_llrlrrrlrrlrrlrrr : start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.r.r.r.ok :=
  Work.join start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.r.r.r (by decide +kernel) part_llrlrrrlrrlrrlrrrl part_llrlrrrlrrlrrlrrrr

theorem part_llrlrrrlrrlrrlrr : start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.r.r.ok :=
  Work.join start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.r.r (by decide +kernel) part_llrlrrrlrrlrrlrrl part_llrlrrrlrrlrrlrrr

theorem part_llrlrrrlrrlrrlr : start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.r.ok :=
  Work.join start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.r (by decide +kernel) part_llrlrrrlrrlrrlrl part_llrlrrrlrrlrrlrr

theorem part_llrlrrrlrrlrrl : start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.ok :=
  Work.join start.l.l.r.l.r.r.r.l.r.r.l.r.r.l (by decide +kernel) part_llrlrrrlrrlrrll part_llrlrrrlrrlrrlr

theorem part_llrlrrrlrrlrrrll : start.l.l.r.l.r.r.r.l.r.r.l.r.r.r.l.l.ok := by
  apply Work.checked _ 0x1ba3a6d0
  decide +kernel

theorem part_llrlrrrlrrlrrrlrl : start.l.l.r.l.r.r.r.l.r.r.l.r.r.r.l.r.l.ok := by
  apply Work.checked _ 0x6ad369c3599cc3b31c766d87360eb63607b1ce8723ce6341cf23e60f47a06bc65a35b1a5b3235ab06cd9ac39b072f29d0ec766c1b3ac6ce037273a0dc9b0da6c0ddc706d9c1d3d47b1c73038fa135a5d3a39c26b2d9b11ccb64b65b2474b4d86cd8db03e69c1c794eca1d98ecc26cad53546d8db00
  decide +kernel

theorem part_llrlrrrlrrlrrrlrrll : start.l.l.r.l.r.r.r.l.r.r.l.r.r.r.l.r.r.l.l.ok := by
  apply Work.checked _ 0x1dd0e3e18f3398e6c3b1b03c78766c3879639d9b01cf983c78370799b0ecd83e633ce18799b00e966e3393a9d9a1d86ecd0738e039e9c721e7660e3e863d639c798e0eb473806dc5c836cd86e16d6c3626cd8d2d9b361b61365ce22d69b36366c2b5a6b450db1a5b25b2ad54da0cd95acd586ad5116cd8e6730f1d30cd9b1b361b61366cd8d932d9b1b251ccd96a1b36399b06c6cd95a366ad0d96cd8226e8d8b66c4d99da1cf419ab36233a6c696d8d275a399cc3b1d383636cd86d8443b361e46d69696cda1b2e0dc6726b4d48766c6c6e0ecd83b36366c366c6cd81d56cd86c07e383c8f6c6d81e703ac71e6c7383b3601b2b653995ba3742c356a9b2b6d1b1608
  decide +kernel

theorem part_llrlrrrlrrlrrrlrrlr : start.l.l.r.l.r.r.r.l.r.r.l.r.r.r.l.r.r.l.r.ok := by
  apply Work.checked _ 0x73ce390cf13665b3626ad9b116d8d2da6926ccb992d983cc67c8e1d4e766c06cf31c37072d4d688
  decide +kernel

theorem part_llrlrrrlrrlrrrlrrl : start.l.l.r.l.r.r.r.l.r.r.l.r.r.r.l.r.r.l.ok :=
  Work.join start.l.l.r.l.r.r.r.l.r.r.l.r.r.r.l.r.r.l (by decide +kernel) part_llrlrrrlrrlrrrlrrll part_llrlrrrlrrlrrrlrrlr

theorem part_llrlrrrlrrlrrrlrrrll : start.l.l.r.l.r.r.r.l.r.r.l.r.r.r.l.r.r.r.l.l.ok := by
  apply Work.checked _ 0x1cd8e70d4f2636731ccf18763674c1b4d39689ab3634356d9b0d86d8dc39c1cdc38dc63596cd5686b2c366c6ce61cdb078d80ea71b369b43668766c359cc395b361cd8e6366c036b51b5a83a70
  decide +kernel

theorem part_llrlrrrlrrlrrrlrrrlrl : start.l.l.r.l.r.r.r.l.r.r.l.r.r.r.l.r.r.r.l.r.l.ok := by
  apply Work.checked _ 0x6cd9b0d9b360
  decide +kernel

theorem part_llrlrrrlrrlrrrlrrrlrrl : start.l.l.r.l.r.r.r.l.r.r.l.r.r.r.l.r.r.r.l.r.r.l.ok := by
  apply Work.checked _ 0x1cda370b4d5a9ab35686d4d5ab416c8d6c6b35a1b636178da26ad36568d69ad2b50d9b2b46cd682dad1cd6843c659ad6b0d8b991ad8d8b99366c6cd86b6366c16d35a39b420
  decide +kernel

theorem part_llrlrrrlrrlrrrlrrrlrrr : start.l.l.r.l.r.r.r.l.r.r.l.r.r.r.l.r.r.r.l.r.r.r.ok := by
  apply Work.checked _ 0x7b1da1e3b03966f0dc0d6b4d3b1ce1ce1ae63683597398dc360d8dc6c7386cd8d68d9cc1ce363a6c35a6d072cd0e71a731b331b1ab5395a35cb01ba3cb1f3037439bc870d5b98d89b519b3636c3369c4d8732d33566a6c03e4e3b638790ecc79c6c1e63b63680d9e4e1d98eb98076731ce3ce1c1d8ee4701ece636c1c6dd1b836569c875cc6b60f4e83b8d87a701db1e0f23b35b0db81e703b36367076c6d81e6d1cda0ed8db0036cd96c996ad4a399b34366b1e70e39803b36c36c1da706db1b366a1b35b036cd9ac39b407a6e1ce0f363703e59ce390ecc767076c6c6cd83b36636c03b961dc9ada7007b479c38f3870763ae71800
  decide +kernel

theorem part_llrlrrrlrrlrrrlrrrlrr : start.l.l.r.l.r.r.r.l.r.r.l.r.r.r.l.r.r.r.l.r.r.ok :=
  Work.join start.l.l.r.l.r.r.r.l.r.r.l.r.r.r.l.r.r.r.l.r.r (by decide +kernel) part_llrlrrrlrrlrrrlrrrlrrl part_llrlrrrlrrlrrrlrrrlrrr

theorem part_llrlrrrlrrlrrrlrrrlr : start.l.l.r.l.r.r.r.l.r.r.l.r.r.r.l.r.r.r.l.r.ok :=
  Work.join start.l.l.r.l.r.r.r.l.r.r.l.r.r.r.l.r.r.r.l.r (by decide +kernel) part_llrlrrrlrrlrrrlrrrlrl part_llrlrrrlrrlrrrlrrrlrr

theorem part_llrlrrrlrrlrrrlrrrl : start.l.l.r.l.r.r.r.l.r.r.l.r.r.r.l.r.r.r.l.ok :=
  Work.join start.l.l.r.l.r.r.r.l.r.r.l.r.r.r.l.r.r.r.l (by decide +kernel) part_llrlrrrlrrlrrrlrrrll part_llrlrrrlrrlrrrlrrrlr

theorem part_llrlrrrlrrlrrrlrrrr : start.l.l.r.l.r.r.r.l.r.r.l.r.r.r.l.r.r.r.r.ok := by
  apply Work.checked _ 0x1e63a3bc361b66c0ecd8e4766c6839e47c8753a836a9b4cb51ad50d9b61cd839753874ed360d6b36078ce61b1ce0
  decide +kernel

theorem part_llrlrrrlrrlrrrlrrr : start.l.l.r.l.r.r.r.l.r.r.l.r.r.r.l.r.r.r.ok :=
  Work.join start.l.l.r.l.r.r.r.l.r.r.l.r.r.r.l.r.r.r (by decide +kernel) part_llrlrrrlrrlrrrlrrrl part_llrlrrrlrrlrrrlrrrr

theorem part_llrlrrrlrrlrrrlrr : start.l.l.r.l.r.r.r.l.r.r.l.r.r.r.l.r.r.ok :=
  Work.join start.l.l.r.l.r.r.r.l.r.r.l.r.r.r.l.r.r (by decide +kernel) part_llrlrrrlrrlrrrlrrl part_llrlrrrlrrlrrrlrrr

theorem part_llrlrrrlrrlrrrlr : start.l.l.r.l.r.r.r.l.r.r.l.r.r.r.l.r.ok :=
  Work.join start.l.l.r.l.r.r.r.l.r.r.l.r.r.r.l.r (by decide +kernel) part_llrlrrrlrrlrrrlrl part_llrlrrrlrrlrrrlrr

theorem part_llrlrrrlrrlrrrl : start.l.l.r.l.r.r.r.l.r.r.l.r.r.r.l.ok :=
  Work.join start.l.l.r.l.r.r.r.l.r.r.l.r.r.r.l (by decide +kernel) part_llrlrrrlrrlrrrll part_llrlrrrlrrlrrrlr

theorem part_llrlrrrlrrlrrrrl : start.l.l.r.l.r.r.r.l.r.r.l.r.r.r.r.l.ok := by
  apply Work.checked _ 0x6cad39c7856a35a569ce39c2b50d66ab51aad371c56a0
  decide +kernel

theorem part_llrlrrrlrrlrrrrrl : start.l.l.r.l.r.r.r.l.r.r.l.r.r.r.r.r.l.ok := by
  apply Work.checked _ 0x1b6c6366cd8f0372d1726ae535a346cdd0db0753b30eb1e71b037960dd1c35b326b6646b34d6986cd8371b355e286cd80f8d9b0dc1f1c6e06d99acd0d8d9ae436760d72d34e6e1ce1b3835a67639c39c3660d8dc6c7273634738dc3a4d5863596b31a700
  decide +kernel

theorem part_llrlrrrlrrlrrrrrrlllll : start.l.l.r.l.r.r.r.l.r.r.l.r.r.r.r.r.r.l.l.l.l.l.ok := by
  apply Work.checked _ 0x6cdc39c39b0d99b0d9b1b1b618dc6e1ce3b27076371b81b368d9b06ce6399cc3c6ce60e60d3a9c56a5b2d929d9b0e3b361c3acc766c0f2e4761d3b3035a69b30b99cc738d86e363986b10
  decide +kernel

theorem part_llrlrrrlrrlrrrrrrllllr : start.l.l.r.l.r.r.r.l.r.r.l.r.r.r.r.r.r.l.l.l.l.r.ok := by
  apply Work.checked _ 0x1ce39c39c73839c738738e70369b46ce42d9b1cce61b363673064d95a99ccad31b398dc366c36c6c6e0d9b0e71ce1ce1d3b0dc1d34d6861d9b0e365b26cb646cd86cb64d5a8c1ce3656a66e2b530e71d9b0e06b535a8d69ad05b2ab54d9b1b1b3636199b4d365a28e66cd8d933366c6c94366cd8d93335a6a51ccd9a0d88ecd871d9b0e1d98ecd81d9a6cd83b0e9d606ccd6173398ec70dc6c730d89d9b0ecd83656ca726cad4d9b03b38766c1bb380ecd871d9c3b3607663b360dd9b00d69b46b4d682e66cacd9b0d954738ece1c1cce6399d9c306d10
  decide +kernel

theorem part_llrlrrrlrrlrrrrrrllll : start.l.l.r.l.r.r.r.l.r.r.l.r.r.r.r.r.r.l.l.l.l.ok :=
  Work.join start.l.l.r.l.r.r.r.l.r.r.l.r.r.r.r.r.r.l.l.l.l (by decide +kernel) part_llrlrrrlrrlrrrrrrlllll part_llrlrrrlrrlrrrrrrllllr

theorem part_llrlrrrlrrlrrrrrrlllr : start.l.l.r.l.r.r.r.l.r.r.l.r.r.r.r.r.r.l.l.l.r.ok := by
  apply Work.checked _ 0x1e2cf3b30ecc7a701b879d9c838357661b38d98d9b06d96872cea799a0e1e3c3ba37070eb1c6cd8e0f661ed381da6b61b4db03e41b8e9c036aea763c39833d10dd169dd60ce4f51f38d8771b8073c1e9d99b3603c070
  decide +kernel

theorem part_llrlrrrlrrlrrrrrrlll : start.l.l.r.l.r.r.r.l.r.r.l.r.r.r.r.r.r.l.l.l.ok :=
  Work.join start.l.l.r.l.r.r.r.l.r.r.l.r.r.r.r.r.r.l.l.l (by decide +kernel) part_llrlrrrlrrlrrrrrrllll part_llrlrrrlrrlrrrrrrlllr

theorem part_llrlrrrlrrlrrrrrrllr : start.l.l.r.l.r.r.r.l.r.r.l.r.r.r.r.r.r.l.l.r.ok := by
  apply Work.checked _ 0x1b36363670d9b46d4738337a1bb6381ba1b8dd0e1ad35a365b2369ad1ad072366ba91b371b186cd8d9b073636a6d43673816f48d6d94e43791b0d9b1ba360d5a9b32b66c51ad3595cb4a1ad35a8d69ad023966e52e45b33935a6ab546b489b366c63669b34db1b0366c6c3729b946ae537196e3621ce36a0b66c6b336c6c61b3636c1ad3556aa8d9b16cd89b362d9b10d69ad1ad35a04356cb4d9c6cc1acd35c9ad0e59a9b62d9b18e5c81e4c6d3659b8d16cce4d69ad1b220
  decide +kernel

theorem part_llrlrrrlrrlrrrrrrll : start.l.l.r.l.r.r.r.l.r.r.l.r.r.r.r.r.r.l.l.ok :=
  Work.join start.l.l.r.l.r.r.r.l.r.r.l.r.r.r.r.r.r.l.l (by decide +kernel) part_llrlrrrlrrlrrrrrrlll part_llrlrrrlrrlrrrrrrllr

theorem part_llrlrrrlrrlrrrrrrlr : start.l.l.r.l.r.r.r.l.r.r.l.r.r.r.r.r.r.l.r.ok := by
  apply Work.checked _ 0x1b66cb352d99b272c439c6eca83b368766c0d6cb4d3b1e1ce1d39c1ad8da0d96978ce639cc30d8d9ce2b54b9c564395a6a9a6cd80
  decide +kernel

theorem part_llrlrrrlrrlrrrrrrl : start.l.l.r.l.r.r.r.l.r.r.l.r.r.r.r.r.r.l.ok :=
  Work.join start.l.l.r.l.r.r.r.l.r.r.l.r.r.r.r.r.r.l (by decide +kernel) part_llrlrrrlrrlrrrrrrll part_llrlrrrlrrlrrrrrrlr

theorem part_llrlrrrlrrlrrrrrrrllll : start.l.l.r.l.r.r.r.l.r.r.l.r.r.r.r.r.r.r.l.l.l.l.ok := by
  apply Work.checked _ 0x1b362d9b139c66ad4d86b61e26cb569c35b830d8f1b361b878c7366c370d1acb598dc39c6b60f1dc0d9b87360d666b26d1ce366c1d8ed81e8f01b0
  decide +kernel

theorem part_llrlrrrlrrlrrrrrrrlllrl : start.l.l.r.l.r.r.r.l.r.r.l.r.r.r.r.r.r.r.l.l.l.r.l.ok := by
  apply Work.checked _ 0x6ad3568d9b0e71ce0ec6e39c0da6cd61cdb03566a6d1cce7078d9ce070d9b1b1cd86ccd86cd8e70e6c3666c1b36366c39b360db1b0d9b1ce37076371b81b3639b01b3961b2d9365a366c39c5b89b2d18d9b1b3986cd8d86cd8d69ad0db1b41b361ce39c39c738371b8738366c6b4d686cd8d68306b4d36c6d8730d69a73639b0e60d9c36ce1b1b36364d9a39371b86c9b634606b35a3569ab4366d35a06cd8e639b0cda6c6d84d9b1ce361ce71b06c6cd8d9b0db3608d68e65cc9b19b2d92c738e70e71ce0e71ce1ce0d726b43366c6cd86cd8e619835a673636c361acb6c6d846b46cd8e71ce1b26d3466cd8d933039c0d8
  decide +kernel
