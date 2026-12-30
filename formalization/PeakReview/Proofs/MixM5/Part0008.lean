module

public import PeakReview.Proofs.MixM5.Part0007

/-! Mixed root 5, leaves 173513 through 195054 of the proposed subdivision.
The unsigned trace checks both children even if an earlier guard could have closed their parent. -/

@[expose] public section

namespace StatePeaks.Proof.Mesh.Fast.M5

set_option maxHeartbeats 40000000
set_option maxRecDepth 32768

theorem part_lrrrlllrlrrllrrllr : start.l.r.r.r.l.l.l.r.l.r.r.l.l.r.r.l.l.r.ok := by
  apply Work.checked _ 0x6cd8d9b0d9b1b360b66c6cd86cd8d9b04d9b1b361b36366c16cd8d9b0d9b1b3608d9b1b361b363616cd8d9b0d9b1b3609b36366c369b42d9b1b361b36366b410d9b1b361b361b36366c366c6cd81b36366c366c366c6cd86d9b016cd8d9366c6cd8366c6c9b36366d030da6cd86cd8d9b05b35b0d6c6cd826cd8d9b0d9b1b360b6c6cd86cd8d9b046cd8d9b0d9b1b360b66c6cd86cd8d9b04d9b1b361b36366c16cd8d9b0d9b1b36086d366c366c6cd8366b61ad8d9b0366c6cd86cd8d9b06b6366c360b66c6cd86cd8d9b06cd8d9b0d9b1b3606cd8d9b0d9b1b360d9b1b361b66c060
  decide +kernel

theorem part_lrrrlllrlrrllrrll : start.l.r.r.r.l.l.l.r.l.r.r.l.l.r.r.l.l.ok :=
  Work.join start.l.r.r.r.l.l.l.r.l.r.r.l.l.r.r.l.l (by decide +kernel) part_lrrrlllrlrrllrrlll part_lrrrlllrlrrllrrllr

theorem part_lrrrlllrlrrllrrlr : start.l.r.r.r.l.l.l.r.l.r.r.l.l.r.r.l.r.ok := by
  apply Work.checked _ 0x1cd6d0b6d136c6d35b05cd6d08da6cd86cd8d9b05b368d6c6cd826b6366c366c6cd82da6b61b36366c10e6b686da1b368db360db1b05b4d6c366c6cd8366d1ad8d9b0366c6cd86cd8d9b06b6366c3608e66d8f05cdb0dc35b46d35b06d366d0278e39b1b60b69b368736c1b35b0db360db1b0435b46d35b06d366d06d366c36366d1b05b36366c366c6cd836c6cd86cd8d9b0366c6cd86d9b06cd8d9b0d826cd6c3635b46c366c6cd82d9b1b361b1ad8d9b0d86d9b0d8d9b047368dc369b1cd82d9b46d366c1b6366b606b358d8d69b04e6c7361b36366c16d35b0d8d9b46c366c6cd820
  decide +kernel

theorem part_lrrrlllrlrrllrrl : start.l.r.r.r.l.l.l.r.l.r.r.l.l.r.r.l.ok :=
  Work.join start.l.r.r.r.l.l.l.r.l.r.r.l.l.r.r.l (by decide +kernel) part_lrrrlllrlrrllrrll part_lrrrlllrlrrllrrlr

theorem part_lrrrlllrlrrllrrrll : start.l.r.r.r.l.l.l.r.l.r.r.l.l.r.r.r.l.l.ok := by
  apply Work.checked _ 0x6b4d9a6cd0b69acd6136b45d688d69b36366c16b4d9a6cd09b35a2dad10d9b1b361b36366c16cd3668d9b1b3609ab4d9b1b360b5a6cd366846cd8d9b0d9b1b360b66c6cd86cd8d9b04d66a6cd8d9b05ad366c6cd820dad175a272e46cd68b6b44ec5c86b4d9b1b360b5a6cd36684d9acd45b5a2359ac6cd8d9b05ad366c6cd826b4d66b0b66b440
  decide +kernel

theorem part_lrrrlllrlrrllrrrlrl : start.l.r.r.r.l.l.l.r.l.r.r.l.l.r.r.r.l.r.l.ok := by
  apply Work.checked _ 0x1b36369b360b69b35b04d69ad35a16cd688da6c736370d8d6c761b05acd9b1d8e3609ad3669b360b69acd610da6b61ad8d9b05ada369b3609ad366c366c6cd82d9ac6b6366c11b8e36366c7361b0d9b1b360b66c6e3c361b36366c1366c6cd86cd8d9b05b34d9a366c6cd820
  decide +kernel

theorem part_lrrrlllrlrrllrrrlrr : start.l.r.r.r.l.l.l.r.l.r.r.l.l.r.r.r.l.r.r.ok := by
  apply Work.checked _ 0x1b39c37478763c0dc71b1b3639b0d82d6c733986cd8e6c6e1b04d69b346cd8d9b05ad8d9b1b3608d6d68761b63b0769b0eb0d6c7606cd8d9b0d8d9b1b361b05d8e8ec70e97638366c6cd86c6cd8d9b0d827334f1c6c366c6cd82d66b1b36366c10e66c736370d86cd8d9b05b363c71b0d9b1b3609b36366c366c6cd82d9b1b361b36366c11b36366c36366c6cd86cd8d9b0366c6cd82d9b1b361b1b36366c361b36366c1366c6cd8d9b0d86cd8d9b05b36366c366c6cd820
  decide +kernel

theorem part_lrrrlllrlrrllrrrlr : start.l.r.r.r.l.l.l.r.l.r.r.l.l.r.r.r.l.r.ok :=
  Work.join start.l.r.r.r.l.l.l.r.l.r.r.l.l.r.r.r.l.r (by decide +kernel) part_lrrrlllrlrrllrrrlrl part_lrrrlllrlrrllrrrlrr

theorem part_lrrrlllrlrrllrrrl : start.l.r.r.r.l.l.l.r.l.r.r.l.l.r.r.r.l.ok :=
  Work.join start.l.r.r.r.l.l.l.r.l.r.r.l.l.r.r.r.l (by decide +kernel) part_lrrrlllrlrrllrrrll part_lrrrlllrlrrllrrrlr

theorem part_lrrrlllrlrrllrrrr : start.l.r.r.r.l.l.l.r.l.r.r.l.l.r.r.r.r.ok := by
  apply Work.checked _ 0x6e2e4e6d85b88d6d1b4d9b05b635b426cd635b1b360b5a6d35b0439b616e26d35b42e6d846cd6c35b1b360b6c6d35b04da6cd86cd8d9b05b35b0d6c6cd820d69cb47368b7139b616da21cb4f17239b616e26d8d9b42e6d840da6cda173689b5a2eb11ad3669b342d9b36136b45d6886b68da6b60b69b3684d69ad366c16b4d9ad08d9b1b361b36366c16d35a366c6cd826b4d9b1b360b5a6cd366841e2e4e5a36b45d89cb439b45b89cd68b6d11ad369b360b69b35a1366ad16d6880
  decide +kernel

theorem part_lrrrlllrlrrllrrr : start.l.r.r.r.l.l.l.r.l.r.r.l.l.r.r.r.ok :=
  Work.join start.l.r.r.r.l.l.l.r.l.r.r.l.l.r.r.r (by decide +kernel) part_lrrrlllrlrrllrrrl part_lrrrlllrlrrllrrrr

theorem part_lrrrlllrlrrllrr : start.l.r.r.r.l.l.l.r.l.r.r.l.l.r.r.ok :=
  Work.join start.l.r.r.r.l.l.l.r.l.r.r.l.l.r.r (by decide +kernel) part_lrrrlllrlrrllrrl part_lrrrlllrlrrllrrr

theorem part_lrrrlllrlrrllr : start.l.r.r.r.l.l.l.r.l.r.r.l.l.r.ok :=
  Work.join start.l.r.r.r.l.l.l.r.l.r.r.l.l.r (by decide +kernel) part_lrrrlllrlrrllrl part_lrrrlllrlrrllrr

theorem part_lrrrlllrlrrll : start.l.r.r.r.l.l.l.r.l.r.r.l.l.ok :=
  Work.join start.l.r.r.r.l.l.l.r.l.r.r.l.l (by decide +kernel) part_lrrrlllrlrrlll part_lrrrlllrlrrllr

theorem part_lrrrlllrlrrlrl : start.l.r.r.r.l.l.l.r.l.r.r.l.r.l.ok := by
  apply Work.checked _ 0x6cd8d9b0d9ac6cd6835b1ad86cd8d9ac0d66b1ad35a1ad35a35a6b41b36366b0d9b1ad35a0366b1b638d686b35a35a6b41ad8d6c366b1b35a06b4dc5c8e5a769b0bb10f169ba2f11b9d0bb1366d86b6366c16e366b608359ad1ad35a1ad35a3969cdb0bc40359ad1ad35a1ad35a35a6b41b36359ad0d686b4d68d69cb43696ce6235ad35a1ab6906b4e5a35a770bb10e5a78b91d8b9371b4d6c1736d08359ad1ad35a1ad35a35a78b9037172736c2dc46da369b360b9ada1369ad86b6366c16b68da6cd821b8e3a6b68736c0b6d1b4d9b074d6d06d366c366c6cd8366b61ad8d9b011ad3968dc5c9cdb42dd10d9cc5b8e369b36c1cdb0202
  decide +kernel

theorem part_lrrrlllrlrrlrrl : start.l.r.r.r.l.l.l.r.l.r.r.l.r.r.l.ok := by
  apply Work.checked _ 0x1
  decide +kernel

theorem part_lrrrlllrlrrlrrrlll : start.l.r.r.r.l.l.l.r.l.r.r.l.r.r.r.l.l.l.ok := by
  apply Work.checked _ 0x6b63c71cd8dc0d9b1b360b69b361b36366c1366c736370d86cd8d9b05ad8d9b0d9b1b3608d9b1cd86cd8d9b06ce34dc6c3669b3606cd8d85cd8f0d8d9b1b61b36366c0d9b1b3609b36366c363669b361b0d9b1b0b66c6cd8d9b0d86cd8d9b04366c6cd86cd8d85ad8d9b0d9b1b3609b36366c366c2d9b1b361b36366c11b370d8d8d93c71b1cd8e6c361b360b66c6c9b36366c10db46d35b05cd6d09b35b0d6c6cd82db46d35b046cd8f19cd8e6c0d9b1b360b69ad86cd8d9b04d9b1cd8e6c361b36366c16cd8d9b0d9b1b36086d8da6b60e6b68369b361b36366c1ada35b1b3602d9b1b361b36366c16b6366c366c6cd826cd8d9b0d9b1b360b66c6cd86cd8d9b040
  decide +kernel

theorem part_lrrrlllrlrrlrrrllr : start.l.r.r.r.l.l.l.r.l.r.r.l.r.r.r.l.l.r.ok := by
  apply Work.checked _ 0x1b36c6e60b73a1369af1c1b3639b1e1b05adb0d6c6cd82366e70dc16cda6e609ad9b1d8366b4db035a6d86c6c2dd8c6ec706cd8db1d86c10da6d86cd8d85b68da6b609ad8d9b0d9b1b0b69ad86cd8d9b046d38d93746b6360b6786c6c6c9ce363b1d86c366c10f169cd6d0b744762e4e746b635b05b36c6d821cdb42f136c6d35b05cdb42371b635b05cda6d09ad8e66c366c6cd82da6d86cd8d9b040
  decide +kernel

theorem part_lrrrlllrlrrlrrrll : start.l.r.r.r.l.l.l.r.l.r.r.l.r.r.r.l.l.ok :=
  Work.join start.l.r.r.r.l.l.l.r.l.r.r.l.r.r.r.l.l (by decide +kernel) part_lrrrlllrlrrlrrrlll part_lrrrlllrlrrlrrrllr

theorem part_lrrrlllrlrrlrrrlr : start.l.r.r.r.l.l.l.r.l.r.r.l.r.r.r.l.r.ok := by
  apply Work.checked _ 0x1ad3968dd1789cd6d0b74435a78b4736d0b71369b35b05cdb420d69ad1ad39686b4d68d69e2d03c5c9b68bc46d8da6b60b9b684d9b46b6366c16d8d9ad821e38e6da1b682db1b4d6c1cdb41b4d6c366c6cd835b46d366c046b4d68dc5c9cdb0b710d73178e39ada1b6820
  decide +kernel

theorem part_lrrrlllrlrrlrrrl : start.l.r.r.r.l.l.l.r.l.r.r.l.r.r.r.l.ok :=
  Work.join start.l.r.r.r.l.l.l.r.l.r.r.l.r.r.r.l (by decide +kernel) part_lrrrlllrlrrlrrrll part_lrrrlllrlrrlrrrlr

theorem part_lrrrlllrlrrlrrrrlll : start.l.r.r.r.l.l.l.r.l.r.r.l.r.r.r.r.l.l.l.ok := by
  apply Work.checked _ 0x1d8bc4db1b35b05cdb4239cda17626cce673637078cd6c7602d6b635d8e04371b35b05cdb09ada369b360b6c6cda11b4da35b1ccd82dc6d8db04d9b8e1d8e366c73606cd8d9b05ad8d6e38366c6cd820
  decide +kernel

theorem part_lrrrlllrlrrlrrrrllr : start.l.r.r.r.l.l.l.r.l.r.r.l.r.r.r.r.l.l.r.ok := by
  apply Work.checked _ 0x6e3731aec780b66d36c135b1ccdd1e073371c39b1b86cd8e6c05b4db0d6c7339c6e02369b61b39b1b60e66b4d8db016e378c6bb1c09d8e356d9b0760ec67669b0eb036d86c6cd86cd8d9b06d8db0d8e9b46c366c6cd80b5d8e1ba46cd8db0d9b1b360d9b1b61b36366c0435b1adc70733639b1b86c16cdb0d6c733609b398dc71cd8dc0d9b1b360b69b3c61b36366c11ccd69b1b60ec71b3636366c0d9b1b361b1b36366c366c6cd80b5d8e1adb1d81b63b0d8e6c761b04d9b61b1b68d86cd8d9b06b635b0d8db1b61b0d9b1b3606cd8d9b1b361b05cd8dc366c7360e746c6cd86cd8d9b0366c6cd820
  decide +kernel

theorem part_lrrrlllrlrrlrrrrll : start.l.r.r.r.l.l.l.r.l.r.r.l.r.r.r.r.l.l.ok :=
  Work.join start.l.r.r.r.l.l.l.r.l.r.r.l.r.r.r.r.l.l (by decide +kernel) part_lrrrlllrlrrlrrrrlll part_lrrrlllrlrrlrrrrllr

theorem part_lrrrlllrlrrlrrrrlr : start.l.r.r.r.l.l.l.r.l.r.r.l.r.r.r.r.l.r.ok := by
  apply Work.checked _ 0x6cd68d9b0ec5c8da6b46cd686b4e5b48d69ad03c5a6cdb1bb1c0b74da11dc2f13a6d1adb1d835cd8ec05b3731bc608366c7361ad1b36366c35a1ad3b17235a6dc2ec40
  decide +kernel

theorem part_lrrrlllrlrrlrrrrl : start.l.r.r.r.l.l.l.r.l.r.r.l.r.r.r.r.l.ok :=
  Work.join start.l.r.r.r.l.l.l.r.l.r.r.l.r.r.r.r.l (by decide +kernel) part_lrrrlllrlrrlrrrrll part_lrrrlllrlrrlrrrrlr

theorem part_lrrrlllrlrrlrrrrr : start.l.r.r.r.l.l.l.r.l.r.r.l.r.r.r.r.r.ok := by
  apply Work.checked _ 0x1ad35a366d1b361cb435a6b472d39b61788366b46cd686b4d68d69ad035a72d1cdb0b7136c6cda1736c21cb4dc5c8e9ada16da26da369ad82e9ada106b4d68e5a78b90d69ad1cb4dc5c80
  decide +kernel

theorem part_lrrrlllrlrrlrrrr : start.l.r.r.r.l.l.l.r.l.r.r.l.r.r.r.r.ok :=
  Work.join start.l.r.r.r.l.l.l.r.l.r.r.l.r.r.r.r (by decide +kernel) part_lrrrlllrlrrlrrrrl part_lrrrlllrlrrlrrrrr

theorem part_lrrrlllrlrrlrrr : start.l.r.r.r.l.l.l.r.l.r.r.l.r.r.r.ok :=
  Work.join start.l.r.r.r.l.l.l.r.l.r.r.l.r.r.r (by decide +kernel) part_lrrrlllrlrrlrrrl part_lrrrlllrlrrlrrrr

theorem part_lrrrlllrlrrlrr : start.l.r.r.r.l.l.l.r.l.r.r.l.r.r.ok :=
  Work.join start.l.r.r.r.l.l.l.r.l.r.r.l.r.r (by decide +kernel) part_lrrrlllrlrrlrrl part_lrrrlllrlrrlrrr

theorem part_lrrrlllrlrrlr : start.l.r.r.r.l.l.l.r.l.r.r.l.r.ok :=
  Work.join start.l.r.r.r.l.l.l.r.l.r.r.l.r (by decide +kernel) part_lrrrlllrlrrlrl part_lrrrlllrlrrlrr

theorem part_lrrrlllrlrrl : start.l.r.r.r.l.l.l.r.l.r.r.l.ok :=
  Work.join start.l.r.r.r.l.l.l.r.l.r.r.l (by decide +kernel) part_lrrrlllrlrrll part_lrrrlllrlrrlr

theorem part_lrrrlllrlrrrl : start.l.r.r.r.l.l.l.r.l.r.r.r.l.ok := by
  apply Work.checked _ 0x1b36366c366c6cd8366c6cd86cd8d9b0366c6cd86cd8d9b06cd8d9b0d6a0d9ac6b4d686b35a35a6b41b36366b0d9b1ad35a06b358e5a72e435a6b472e4dc5c8366c6b4d61b3635a6b4035b3586ada46b4d6a1b4d9b42d9ad846b4d68d69cb435b16cdc708d96b4d686d2d6c43673178e39b46e09b3c70b6c786d3639b046d2d9cc4d6c5ccdc7080b66c6cd86cd8d9b06b6366c36cd81b36366c368db361b06cd8d9b0d9b1b360d9b1b361b36366c0d9b1b361ab66c1b36366c35b2072e4db16e235b26ada46b4d6a1b6366d82da6cda104
  decide +kernel

theorem part_lrrrlllrlrrrr : start.l.r.r.r.l.l.l.r.l.r.r.r.r.ok := by
  apply Work.checked _ 0x1ad8e66c366c6cd8369ad86b6366c0d9b1b361b36366c1b36366c366c6cd80d9b1b86c6cd8db0d9b1b3606cd8d66b41ccd8f19b0d9b1b3606cd8d66b4366b1ad35a0d9b1b361b36366b00d9b1b361b36366c1b36366c366c6cd81b36366c35a366c6cd86b41b3635a6b4359ad1ad35a0d9b1b3586cd8d66b40d66b46b4d686cb5a6b41b36359ad0d6d202d9b46d35b06d8d9b41ad8d9b0d9b1b360da6b61ad8d9b01ad8d6c366c6cd8369b61ad8d6c0d9b1b361b36366c1b36366c366c6cd806b6366c36cd8369ad86c366c6cd86d1b360d9b1b361b36366c1b36366c366c6cd81b36366c35a366c6cd86b404
  decide +kernel

theorem part_lrrrlllrlrrr : start.l.r.r.r.l.l.l.r.l.r.r.r.ok :=
  Work.join start.l.r.r.r.l.l.l.r.l.r.r.r (by decide +kernel) part_lrrrlllrlrrrl part_lrrrlllrlrrrr

theorem part_lrrrlllrlrr : start.l.r.r.r.l.l.l.r.l.r.r.ok :=
  Work.join start.l.r.r.r.l.l.l.r.l.r.r (by decide +kernel) part_lrrrlllrlrrl part_lrrrlllrlrrr

theorem part_lrrrlllrlr : start.l.r.r.r.l.l.l.r.l.r.ok :=
  Work.join start.l.r.r.r.l.l.l.r.l.r (by decide +kernel) part_lrrrlllrlrl part_lrrrlllrlrr

theorem part_lrrrlllrl : start.l.r.r.r.l.l.l.r.l.ok :=
  Work.join start.l.r.r.r.l.l.l.r.l (by decide +kernel) part_lrrrlllrll part_lrrrlllrlr

theorem part_lrrrlllrrl : start.l.r.r.r.l.l.l.r.r.l.ok := by
  apply Work.checked _ 0x1d2f24d7235a6b4369b46e636d8f016e36c6e608f317989d2f291cba4d686e6378c35b369b436c1b366d3686ce700b69b46ec70db63810d69b1b361cce6d86d83b19ada369ad8366b680d6c6ce34d82dce1ae6c6e0763b046b935a35a6c3b1c6d368d6c6b60dc6d8db01d8e36c6d86b6366b0738db1b601ce8d8d935a3a746e1b386b4d68d69ad016b66d3686d835b369b436c0db1ab5820
  decide +kernel

theorem part_lrrrlllrrrll : start.l.r.r.r.l.l.l.r.r.r.l.l.ok := by
  apply Work.checked _ 0x766c6cc2eccd9c13a5a3a976589ae436c6da781b363661d3a3b1b606b35a35a6b435a6b46b50d9b1acd686cd68d66b406e70e364e9d86d8d6c0d69ad1ae46b49acd68d69cb435a6b46b9c40738e4e71ce0d69ad1a9b4d68d6839c726b64d68d419b3b1d83738366c6cd86cd8d9ad06d8d6c366c6cd80dc763b06ce9d06cd68d9ad0d66b46b35a0d6c6b586cd68d9ad00ec761d8ec1d8ec3a741ad35a35a6b41d8ec3b1c3b1d8763b035a6b46b4d686bb11ad9ad0d6808
  decide +kernel

theorem part_lrrrlllrrrlr : start.l.r.r.r.l.l.l.r.r.r.l.r.ok := by
  apply Work.checked _ 0x7671a2ecd8d9139748e5c9ad0db47636c1b39d81ad8d9b0d9b1b360da6b61b36366c06d8db0d6c6b60e9d1d8ec0d9b1b3586cd8d9ad06cd8d9b0d9b1b3601d8ec3a760ec761ba0da6b46cd83b1d87638763b0ec7606b66b435a35a6b405cdc3c35b46d35b06d366d03674e86d86b6366c366c6cd8369b61ad8d9b00dd1c726c763b0e9d83a761b835a08
  decide +kernel

theorem part_lrrrlllrrrl : start.l.r.r.r.l.l.l.r.r.r.l.ok :=
  Work.join start.l.r.r.r.l.l.l.r.r.r.l (by decide +kernel) part_lrrrlllrrrll part_lrrrlllrrrlr

theorem part_lrrrlllrrrrl : start.l.r.r.r.l.l.l.r.r.r.r.l.ok := by
  apply Work.checked _ 0x79c763b06ce9d02dce36c6d83674e813bb0d8d9b05ec761b1d8ec3608ed8ec17731d82766c6cc2ecd8d9b043673a1b61adb1c35b63c0d9ad1b35a0da6d1ad8d6c06cda6d0db0d6cd8db06cd9b1b606d8f0d68d9b1b61ad06e6378c35ac6cd6806d8db0d9b1b358369b46b635b035a6b46b4d686b4d68d69e2e41b35a366b435a6b46b4d680d6c6b586cd63686d36c35b1ad81ad3968d69d2e435a6d8bb11ada7610d66b46b4d686b4d68d69e2d005ccdc6d36c1b39c0f19cda36c6d8366d3680d9b4da1b706b635ac366b46cd6836c6d86cd8d9ac06e36c6d836738366b1b35a1acd68d66b41b635b0d9ad1b35a008
  decide +kernel

theorem part_lrrrlllrrrrr : start.l.r.r.r.l.l.l.r.r.r.r.r.ok := by
  apply Work.checked _ 0x1dc763b06ce9d02f38ec760d9d3a04ecd8d9b05d9b1b3608ed8ec176c7609d992ecd8e443b19b368d6c6b60d9b3681d8e369b46b635b363b01b8db1b601ce36c6d8366d368366c6cd86cd8d9b06b635b0d9b1b3603a6d1ad8d6c1b369b41b36366b0d9ac6b4d6835b1b361b36366c016b9b87835b39c36c0db1d86cdb0d6c6cd836c6d35b01b70ec36c6d86cd8d9b06d368d6c6b6008
  decide +kernel

theorem part_lrrrlllrrrr : start.l.r.r.r.l.l.l.r.r.r.r.ok :=
  Work.join start.l.r.r.r.l.l.l.r.r.r.r (by decide +kernel) part_lrrrlllrrrrl part_lrrrlllrrrrr

theorem part_lrrrlllrrr : start.l.r.r.r.l.l.l.r.r.r.ok :=
  Work.join start.l.r.r.r.l.l.l.r.r.r (by decide +kernel) part_lrrrlllrrrl part_lrrrlllrrrr

theorem part_lrrrlllrr : start.l.r.r.r.l.l.l.r.r.ok :=
  Work.join start.l.r.r.r.l.l.l.r.r (by decide +kernel) part_lrrrlllrrl part_lrrrlllrrr

theorem part_lrrrlllr : start.l.r.r.r.l.l.l.r.ok :=
  Work.join start.l.r.r.r.l.l.l.r (by decide +kernel) part_lrrrlllrl part_lrrrlllrr

theorem part_lrrrlll : start.l.r.r.r.l.l.l.ok :=
  Work.join start.l.r.r.r.l.l.l (by decide +kernel) part_lrrrllll part_lrrrlllr

theorem part_lrrrllrlll : start.l.r.r.r.l.l.r.l.l.l.ok := by
  apply Work.checked _ 0x1b34d98d69ac6b360d9a6cc6b36366c0d5b3351ab568359a6cd3661acd3669b30753a83a5a74b46b4d686b366c6b435ad360d9a6cd8d6c1acd69b40b5b4d87586b5a6c3b3411b4b5a6b43ac746b668eb05d2e988762e93a5a35a68da6c6cd8d9b06b35ad06b34d96c8d69ab416cd69b0d6cd0d5ab61d608d696cc6b69b0d6c356b1d82eb1d1d8e841ad35a359b0e9d1d63a16b4d68359b1b361ad2d90d99a758e8ea62d69a1ab4d696c80
  decide +kernel

theorem part_lrrrllrllrll : start.l.r.r.r.l.l.r.l.l.r.l.l.ok := by
  apply Work.checked _ 0x752e93a9748d5a35a5ad26ccd69b416b4b5a4d66b4d68274ba435a6b46b4d61ad9b1b42ecd1359b34d85ad9a23a9749d4ba40e969a9a9b2d69359ad4d682d56b49ab56a6a135a1ad335356b4d85ad9a26b59a2eb44752e93a580
  decide +kernel

theorem part_lrrrllrllrlrll : start.l.r.r.r.l.l.r.l.l.r.l.r.l.l.ok := by
  apply Work.checked _ 0x1ad69b0bb3135acd17588ea5d274b0d9ac6cd87668bb13ad36176623b169d98ba41b3635a35a74b46b3581acd8d9a35ad1d68768e17668bac4eb45d883669ac74cd8b5c905ad363a5a74b46b35a0d9a6b358d68359a758ba4ec5d235a6b06b3696b408
  decide +kernel

theorem part_lrrrllrllrlrlrll : start.l.r.r.r.l.l.r.l.l.r.l.r.l.r.l.l.ok := by
  apply Work.checked _ 0x74b4eb1748d69ad0d69a6ccd85acd9b1ad09ad34d9b0b666cd8d9b0474ea2d6a76610b59ac6b475a6c2ecc4d6cd8da1769b08eb169d98ba413b31749d98ba46b4d46b636366c2d9a6cd8d9b04d9b1b1b16cd36235b276616b4ec216b34d635b17626ad8b5b11d8bb13b176208
  decide +kernel

theorem part_lrrrllrllrlrlrlr : start.l.r.r.r.l.l.r.l.l.r.l.r.l.r.l.r.ok := by
  apply Work.checked _ 0x75b1b42ecd135b3635a1769b08ecc5d2769a2eb10d9b1b361b36366c16cd8d68d9b1b3609b36366c366c6cd82d9b1ad86cd8d9b046cd8da366c6cd82da69b36366c1366c6b46cd8d9b05ad36366c6cd820e969d62e91ad35a1b34d9b1b360b66cd8d6c135a6c6cd8d9b05b3366c6cd8235b3635b05d69b09acd9b1b360b5b3635a10366cd8d6c16b5b1b09acd66b0b5ad11d69b0bb313acd85d6886cd8d9b0d9b1b360b66c6cd86cd8d9b04d99b31b36366c16ad4d9b1b3608d9b1ad86cd8d9b05ad8da366c6cd826cd3668d9b1b360b666b1b66c107662e93ad1788e969d2c359b1b36366c1acd9a6cd81ad3666cc366c16ccd9b1b360b66cd8d6c135a6d9a16b36202
  decide +kernel

theorem part_lrrrllrllrlrlrl : start.l.r.r.r.l.l.r.l.l.r.l.r.l.r.l.ok :=
  Work.join start.l.r.r.r.l.l.r.l.l.r.l.r.l.r.l (by decide +kernel) part_lrrrllrllrlrlrll part_lrrrllrllrlrlrlr

theorem part_lrrrllrllrlrlrr : start.l.r.r.r.l.l.r.l.l.r.l.r.l.r.r.ok := by
  apply Work.checked _ 0x6b4d35a74b46b3582d66cd8d684d669d2d3a9748d6685acd9a6b08d6b4d85d9a2759a2eb10
  decide +kernel

theorem part_lrrrllrllrlrlr : start.l.r.r.r.l.l.r.l.l.r.l.r.l.r.ok :=
  Work.join start.l.r.r.r.l.l.r.l.l.r.l.r.l.r (by decide +kernel) part_lrrrllrllrlrlrl part_lrrrllrllrlrlrr

theorem part_lrrrllrllrlrl : start.l.r.r.r.l.l.r.l.l.r.l.r.l.ok :=
  Work.join start.l.r.r.r.l.l.r.l.l.r.l.r.l (by decide +kernel) part_lrrrllrllrlrll part_lrrrllrllrlrlr

theorem part_lrrrllrllrlrrl : start.l.r.r.r.l.l.r.l.l.r.l.r.r.l.ok := by
  apply Work.checked _ 0x6b5a6c2eb135ad36176623ac5d2758ba4366c6b61ad35a35a6b41ad36359ad1b3581b36366c3a5a758ba46b4e96835b1b46b4d68d66b016b4d8d66b46cd8359b3635a0d69b1ad35a359ac1b3366c6b408
  decide +kernel

theorem part_lrrrllrllrlrrr : start.l.r.r.r.l.l.r.l.l.r.l.r.r.r.ok := by
  apply Work.checked _ 0x6b4d8d69ad1b3582d66cd8d684d69b1ad35a359ac16ccd9b1ad08d6cd8d85d9a26ad69b0bb3443969d62d1ad35a1b39d0b6c4d6c6d1b36366c16cd35b1ad8235b63685e626cd366c6cd82d6b4da106b4d68d66b43969da6d0bb11d2d3ac5d20769a2ec4eb4d85d988e969d62e90d9b1ad1b36366c16d36366c6cd826cd8d6c366c6cd82d6c6d1b36366c11b4d8d9b1b360b59b3635b04d6c6d1b36366c16cd366c6cd820d69ad1ad35a1ad9b1ad82ed361359b36366c16b5b1ad08ed3617589ad6c6d0bb4d1016b4d68d66b0ea5d26b5a62ecc46ad42d9b1ad1ad3a5a35a6b4135a74b46b3586ad9b1a2d6d3613666cd8d85ad6c6d08d96e885acd635a3ac5a7668ba46b4e96820
  decide +kernel

theorem part_lrrrllrllrlrr : start.l.r.r.r.l.l.r.l.l.r.l.r.r.ok :=
  Work.join start.l.r.r.r.l.l.r.l.l.r.l.r.r (by decide +kernel) part_lrrrllrllrlrrl part_lrrrllrllrlrrr

theorem part_lrrrllrllrlr : start.l.r.r.r.l.l.r.l.l.r.l.r.ok :=
  Work.join start.l.r.r.r.l.l.r.l.l.r.l.r (by decide +kernel) part_lrrrllrllrlrl part_lrrrllrllrlrr

theorem part_lrrrllrllrl : start.l.r.r.r.l.l.r.l.l.r.l.ok :=
  Work.join start.l.r.r.r.l.l.r.l.l.r.l (by decide +kernel) part_lrrrllrllrll part_lrrrllrllrlr

theorem part_lrrrllrllrr : start.l.r.r.r.l.l.r.l.l.r.r.ok := by
  apply Work.checked _ 0x1ad358d9a3ac5a74b46b4d68366c6cd1ad35a35a6b03569d2d3535986b35a66a0d99a6b4d636686b34d9b1b307568ea0
  decide +kernel

theorem part_lrrrllrllr : start.l.r.r.r.l.l.r.l.l.r.ok :=
  Work.join start.l.r.r.r.l.l.r.l.l.r (by decide +kernel) part_lrrrllrllrl part_lrrrllrllrr

theorem part_lrrrllrll : start.l.r.r.r.l.l.r.l.l.ok :=
  Work.join start.l.r.r.r.l.l.r.l.l (by decide +kernel) part_lrrrllrlll part_lrrrllrllr

theorem part_lrrrllrlrl : start.l.r.r.r.l.l.r.l.r.l.ok := by
  apply Work.checked _ 0x1b358d9b0d66b46b35a0d9b1b361b35a366c0d66c6cd86b4d68d69ad06cd8d9b0d69ad1b360366c6cd86cd8d9b06cd8d9b0d9b1b3606cd8d98d9b1b360d9b1b346cd8d9b00d9ad1acd6874ba46b66b435c86b4d68d69ad0e66b9b43b05ccecc742365ad35a1b98b6906cd68d9ac396cd68366b46cd86b435a6b46b4d61ae98b5a6b41ad35a366c365c80
  decide +kernel

theorem part_lrrrllrlrrl : start.l.r.r.r.l.l.r.l.r.r.l.ok := by
  apply Work.checked _ 0x1ad3968d69cb435b6385cb4db1720d69ad1ad35a1b62db10d9d3685dc26d34d9ac6cd82d9ad8da11d98ba4d6b4d85d9886d368d6c6b5839c6d36c0d66b46b4d686b4d68d69cb41b35a366b0d66b46b35a02db1b46b58da174d36c6d826b35a366c35a6b46b42d6c6d1ad35a359ad041cb4ecc5d88d69d2d0e6e1b61b6368d9ac6cd68369b1b635b016b9d0ec3666cd635b06b5b1b40835a6b46b46cb9e135a1ad35a35a6b435a72d1ad35a074b4e968d6a35b26b5b1b05b4b6935b363609ad0d69ad1ad35a1d98ba4d6b4d85d988d69d2d00
  decide +kernel

theorem part_lrrrllrlrrr : start.l.r.r.r.l.l.r.l.r.r.r.ok := by
  apply Work.checked _ 0x1ad35a35a6b435a6b46b4d6835a6b46cd86b4d68d69ad035a6b46b4d686b4e968d69ad06b4d68d9b0d69ad1ad35a0366c6cd86b4d68d66b06cd8d9b0d69ad1b3606cd8d9a35a6b46b358366c6cc6b4d68d9b00
  decide +kernel

theorem part_lrrrllrlrr : start.l.r.r.r.l.l.r.l.r.r.ok :=
  Work.join start.l.r.r.r.l.l.r.l.r.r (by decide +kernel) part_lrrrllrlrrl part_lrrrllrlrrr

theorem part_lrrrllrlr : start.l.r.r.r.l.l.r.l.r.ok :=
  Work.join start.l.r.r.r.l.l.r.l.r (by decide +kernel) part_lrrrllrlrl part_lrrrllrlrr

theorem part_lrrrllrl : start.l.r.r.r.l.l.r.l.ok :=
  Work.join start.l.r.r.r.l.l.r.l (by decide +kernel) part_lrrrllrll part_lrrrllrlr

theorem part_lrrrllrrllll : start.l.r.r.r.l.l.r.r.l.l.l.l.ok := by
  apply Work.checked _ 0x6b9b0ec359ad8da1ada6c0bac746b668eb04d9b46d8db06cda6d06cd8d9b0d9b1b35835b1ad1b36366c05b4d8d6c6b60e66d36835b1ad1b358d9b06d36366c6cd808e6758e85ae926d8db0da6c6b635b07336d02d6e1d86b35b1b435b4d810d9a6cd8d686b35a6c1b34d9b1ad0d66c16b668eb0d6cd1d826cd8d9b0d96b4d60d9b1b361ad4366c6cd86ad46cd6a0b66c6b46b35a366b06b4d8d5a1b363668d5a8d6b1ab5046b668ec35b1d82e99d3135b1b46b46d363686d68d8d9b05b34d6b4359b0da6b46cd820
  decide +kernel
