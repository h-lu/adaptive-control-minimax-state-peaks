module

public import PeakReview.Proofs.MixM4.Part0061

/-! Mixed root 4, leaves 1217669 through 1237274 of the proposed subdivision.
The unsigned trace checks both children even if an earlier guard could have closed their parent. -/

@[expose] public section

namespace StatePeaks.Proof.Mesh.Fast.M4

set_option maxHeartbeats 40000000
set_option maxRecDepth 32768

theorem part_llrlrrrrrrlrlllrrlrrlrr : start.l.l.r.l.r.r.r.r.r.r.l.r.l.l.l.r.r.l.r.r.l.r.r.ok := by
  apply Work.checked _ 0x1b4b672b46365b622d6d26e44d66b17638b64e716c8d86b62d5a732d1b066d2d69365ad223c715a9b98d8b3c7851b366b4366d0cce6d1b8535a9ad1aae714d5ca874e35a9ad4199ad4d68d9ab50a1ace65ca3636c7167329ae9d0db0cce6d1b61419ab58d5a6ad0da5ab356826cd66b0d9b42cdb1cd8535ad361b6615b36366c28d5a6ad47638ae6536715e38a1ad35a355a9ccad50666ad4d66ac35a9acd5a0a6ad4d5a8d9c56ce29d8e2bb1c50d6a6b4732b9c5355b2833356a6acd586b358d5a6ad050e6c6e16d8e26d8d68b6c6d846c6b58d5a6ad0d9acd6834cd9acd686cdac1635a6b46ad5356a1b4e35a9ad0699ad35a6b4366b35a0a0e3566ac6cad365686b358b6569d3a2b410
  decide +kernel

theorem part_llrlrrrrrrlrlllrrlrrlr : start.l.l.r.l.r.r.r.r.r.r.l.r.l.l.l.r.r.l.r.r.l.r.ok :=
  Work.join start.l.l.r.l.r.r.r.r.r.r.l.r.l.l.l.r.r.l.r.r.l.r (by decide +kernel) part_llrlrrrrrrlrlllrrlrrlrl part_llrlrrrrrrlrlllrrlrrlrr

theorem part_llrlrrrrrrlrlllrrlrrl : start.l.l.r.l.r.r.r.r.r.r.l.r.l.l.l.r.r.l.r.r.l.ok :=
  Work.join start.l.l.r.l.r.r.r.r.r.r.l.r.l.l.l.r.r.l.r.r.l (by decide +kernel) part_llrlrrrrrrlrlllrrlrrll part_llrlrrrrrrlrlllrrlrrlr

theorem part_llrlrrrrrrlrlllrrlrrrl : start.l.l.r.l.r.r.r.r.r.r.l.r.l.l.l.r.r.l.r.r.r.l.ok := by
  apply Work.checked _ 0x1b6719ad4d86cd9c0d66b1cda36c0f1726d4da36366c1b68da9d1ca9ad93a8ec71c90d9b4e5a06e8e3670d5ce2e51b33394d7386d8731cda36c306d4d66ce33c641b36c36c03b39b0f2791d9c3b6380d9b1b3a7406d999cc9b1b4d58da1b38ec06ec70dac78e0d66d346d8e1b638d98d9ac6c36c780ece790db06d9b686d81ad35a8da6e4399b360d66b4d8d91b35a790d9b00e6c6e4db1c876c70ed8e0ee361b9b1b600e969b636393939a6c64d9c6cd86cd9b06d361ce1b4d9b0d9b60d88d9726b46d8f06cd8d4d8c6ce70dd9a0db1c369b1ab47335836c6e0d9b1ccd86cd8e61b64e6c860e56a6e636398e6c6c686c6f18d98d969ac6ce1b3636c3670e400
  decide +kernel

theorem part_llrlrrrrrrlrlllrrlrrrrllll : start.l.l.r.l.r.r.r.r.r.r.l.r.l.l.l.r.r.l.r.r.r.r.l.l.l.l.ok := by
  apply Work.checked _ 0x1b3b61cdc1da3c0ec672798e366c6e1c371acdb1b039c6e1b8dd8036c66cd8e1b2e7187272da4d7226ad9c4d732335a6c6ad35a1ad93635b26b41c8da9d19b5936c8d0e70d6a5ab6526d2d6a910db9c33c61b71acd66c6d81d61bb0dd8381ccd8da3671b1b3361b2366c69b8d43a70d696cc9b4b6644d66c6ad935a1acd8d5a6b41b49cd9b0dc35b46d86cd8d6c0d66c6b35839c6cd861b54daa366371b1b66c361b36371b0733670e06d386ad94b66c66b4d68c4d6ca5b356220
  decide +kernel

theorem part_llrlrrrrrrlrlllrrlrrrrlllrl : start.l.l.r.l.r.r.r.r.r.r.l.r.l.l.l.r.r.l.r.r.r.r.l.l.l.r.l.ok := by
  apply Work.checked _ 0x1acd9cc35c9b363670db36036b35a0dd9a1ace7361e381d60f1b166d936a2d1ad35a35a6cc2d35a66d361b4cda6c16c86b36568db1b6169b66c36cd82d90723b1c6d636cd0c6ce3669b6360798e3ce1c371b381ad35ac35a6ad608da99ada3686d1acd8d98db360d9a6b34d81d2d99b38d1d06b636c366c6b60e99b4e0d66e1ad358da70d6d3680e5cc746cd8d98d9b1b360e666ce3601ad93639b16d89b4365ce26c6d3722d66b44da06d98dac1acd8dac39366cd1b360d66cd1b361d36c0ec69acd8d6cd0e46cd36366c6d838d66b346d36c035a6b46b4d6a10
  decide +kernel

theorem part_llrlrrrrrrlrlllrrlrrrrlllrr : start.l.l.r.l.r.r.r.r.r.r.l.r.l.l.l.r.r.l.r.r.r.r.l.l.l.r.r.ok := by
  apply Work.checked _ 0x1b66c366cd8d9c0ec371b66c1c399cc7638d66c6d861cce70e9c76380d6cd366c35ac1d1ad9c6cc6cd366c0ec1b63634d9b346cd8359b361b361b636c0ec66cd8d730d1b34d8db0e3669acd86d3600d59b38b45acd8e70d5a9ab51b360c6b568b66b2d4619ae4d7489b4da2d69b44d6c8b5a6ad1ad5ac356b35a06cd6366b068e716d389ad919ab535a356a6ad435a6d1ad35a0e4335ad49cb5a910
  decide +kernel

theorem part_llrlrrrrrrlrlllrrlrrrrlllr : start.l.l.r.l.r.r.r.r.r.r.l.r.l.l.l.r.r.l.r.r.r.r.l.l.l.r.ok :=
  Work.join start.l.l.r.l.r.r.r.r.r.r.l.r.l.l.l.r.r.l.r.r.r.r.l.l.l.r (by decide +kernel) part_llrlrrrrrrlrlllrrlrrrrlllrl part_llrlrrrrrrlrlllrrlrrrrlllrr

theorem part_llrlrrrrrrlrlllrrlrrrrlll : start.l.l.r.l.r.r.r.r.r.r.l.r.l.l.l.r.r.l.r.r.r.r.l.l.l.ok :=
  Work.join start.l.l.r.l.r.r.r.r.r.r.l.r.l.l.l.r.r.l.r.r.r.r.l.l.l (by decide +kernel) part_llrlrrrrrrlrlllrrlrrrrllll part_llrlrrrrrrlrlllrrlrrrrlllr

theorem part_llrlrrrrrrlrlllrrlrrrrllrl : start.l.l.r.l.r.r.r.r.r.r.l.r.l.l.l.r.r.l.r.r.r.r.l.l.r.l.ok := by
  apply Work.checked _ 0x1cb36c68d9b1b60d6c71b31b4d5a36873636c0db361cc6cd7306d6c3639b06da8dc1b38d9b0d9b3636c0db33661d9ac0d99b36706d9b0db33980d9b1ab4d9686d366b0366c6d80da72d691b3721d8d366c1ace65a9b1ac8d9b4e8d3a5b4e81b369e4072d9b1366c5b48d66b46d1b62d9b10d69ccb991ad66b0e5b20d69b38e70db381cd9a733606ce39c366c6ce06c6cd8d9c2d9c746ce386cd36136c6d8ec17336399b0e6c6d821b71b0db33660e66c6ce3983636b4d9a1b36366c3666cd81b00
  decide +kernel

theorem part_llrlrrrrrrlrlllrrlrrrrllrrll : start.l.l.r.l.r.r.r.r.r.r.l.r.l.l.l.r.r.l.r.r.r.r.l.l.r.r.l.l.ok := by
  apply Work.checked _ 0x1b358d8e6c5ad8d6c835b19ccba635cc8d69b340d9b16cd61b39c2d91b3636366c5b2d8d6c0359b346d8db05b4e3a6369d1d3839e09b4e9c2d99d3361b11ad6366c6cd82d99b4e346e8db4136ce1b16d637086cd3668ec70b69d1cc6ce8d9c1b63c135b1e385ccd8e99b0ec708d66cc6cd8d985ce398d9c730d9ad1b3609b4d6c6d0b6673361cd8d9b040
  decide +kernel

theorem part_llrlrrrrrrlrlllrrlrrrrllrrlr : start.l.l.r.l.r.r.r.r.r.r.l.r.l.l.l.r.r.l.r.r.r.r.l.l.r.r.l.r.ok := by
  apply Work.checked _ 0x6d8b66731b3361366c5ad636c7608e5a5b36689cce5c3671b384396b626cb5b1cc46e4d696cd9883669d8d9b0ec6cd81ad3674731b3636701b2d935a366c356c9ad46d3681b1ccd35b1b1ad8366c6c6d8e1b4d35a0d66cc6d366c366cd81b38d8d9b1b3839ad1cd680d1b9c6c36ce38d9b1c0da6c6ce1ad935a8db26d036372ce6721acd35b1ad0d9a6b4d681cc0
  decide +kernel

theorem part_llrlrrrrrrlrlllrrlrrrrllrrl : start.l.l.r.l.r.r.r.r.r.r.l.r.l.l.l.r.r.l.r.r.r.r.l.l.r.r.l.ok :=
  Work.join start.l.l.r.l.r.r.r.r.r.r.l.r.l.l.l.r.r.l.r.r.r.r.l.l.r.r.l (by decide +kernel) part_llrlrrrrrrlrlllrrlrrrrllrrll part_llrlrrrrrrlrlllrrlrrrrllrrlr

theorem part_llrlrrrrrrlrlllrrlrrrrllrrr : start.l.l.r.l.r.r.r.r.r.r.l.r.l.l.l.r.r.l.r.r.r.r.l.l.r.r.r.ok := by
  apply Work.checked _ 0x6ce6c6e0ecd8359ccd0d8d9b16cd8d98e626d2d66b1cc43731b6706d61a6d99b435b386b98360e66c7c61b36366c6b606e71c6ce0dcce36701b338d9b18db346d9c6cc06b3568d9c5cc9b3636c2db1e10dac6ad3b1c5cc81b369b0d9b03569ad8cb946cd8b59ad0d9a5b21ab4d9b15b28d96cd89b4cb641acd9a36c6c39b36366c0d66b0d6c6ce398d9c7381b669b3606ce39c3671ce03669cd1ad35a1b366c6b606cd61b358d99cc6d9c0db34d9b039c72738e60366d386cd80
  decide +kernel

theorem part_llrlrrrrrrlrlllrrlrrrrllrr : start.l.l.r.l.r.r.r.r.r.r.l.r.l.l.l.r.r.l.r.r.r.r.l.l.r.r.ok :=
  Work.join start.l.l.r.l.r.r.r.r.r.r.l.r.l.l.l.r.r.l.r.r.r.r.l.l.r.r (by decide +kernel) part_llrlrrrrrrlrlllrrlrrrrllrrl part_llrlrrrrrrlrlllrrlrrrrllrrr

theorem part_llrlrrrrrrlrlllrrlrrrrllr : start.l.l.r.l.r.r.r.r.r.r.l.r.l.l.l.r.r.l.r.r.r.r.l.l.r.ok :=
  Work.join start.l.l.r.l.r.r.r.r.r.r.l.r.l.l.l.r.r.l.r.r.r.r.l.l.r (by decide +kernel) part_llrlrrrrrrlrlllrrlrrrrllrl part_llrlrrrrrrlrlllrrlrrrrllrr

theorem part_llrlrrrrrrlrlllrrlrrrrll : start.l.l.r.l.r.r.r.r.r.r.l.r.l.l.l.r.r.l.r.r.r.r.l.l.ok :=
  Work.join start.l.l.r.l.r.r.r.r.r.r.l.r.l.l.l.r.r.l.r.r.r.r.l.l (by decide +kernel) part_llrlrrrrrrlrlllrrlrrrrlll part_llrlrrrrrrlrlllrrlrrrrllr

theorem part_llrlrrrrrrlrlllrrlrrrrlr : start.l.l.r.l.r.r.r.r.r.r.l.r.l.l.l.r.r.l.r.r.r.r.l.r.ok := by
  apply Work.checked _ 0x75a763836b636390d66cb46f26d0db06db30ce636b1ad36717321b356876380f4d9b0e6cd81d95b63c0758db30e366d0dc6cd835b333536b61b1cc6da36233969b1b36370da6c1ab4b66c6d8618d7326b9466b3635a634037358d5a731acd8e41e746e0fc703b3969b67036c1d95cd8db003a5a6b4d8d2e653671b8d8738d9b06e4e19b4d6c39b4323656a7386b634c9bb34363760d9e0da66b1cb583a70d9b1b361ad8d86c4365b3670db0e61ada711b1e4d3656a6d386cd8d4d880
  decide +kernel

theorem part_llrlrrrrrrlrlllrrlrrrrl : start.l.l.r.l.r.r.r.r.r.r.l.r.l.l.l.r.r.l.r.r.r.r.l.ok :=
  Work.join start.l.l.r.l.r.r.r.r.r.r.l.r.l.l.l.r.r.l.r.r.r.r.l (by decide +kernel) part_llrlrrrrrrlrlllrrlrrrrll part_llrlrrrrrrlrlllrrlrrrrlr

theorem part_llrlrrrrrrlrlllrrlrrrrrll : start.l.l.r.l.r.r.r.r.r.r.l.r.l.l.l.r.r.l.r.r.r.r.r.l.l.ok := by
  apply Work.checked _ 0x6ce398e6c7c0e71ce1b4d99b37039b580dad98dad8369c1b67386d87631ace6ce0db3600d99e4738d8e6d1f01b99b0dad8dad8369c0396c6e19cc9ab5a9b435cc3635b46d8466b568d69b32d50da6cd68371e0cda6b51cda85395729ab9946b634d9b139b1b616cda306b54d6a365729aada7141b4da19ab535672b435a9ab36568321ccb4d69d19b8e88cd9b61b61cc6e3c274e8d6a9ad50d5b4e83670d9ab5686b6a186c0
  decide +kernel

theorem part_llrlrrrrrrlrlllrrlrrrrrlr : start.l.l.r.l.r.r.r.r.r.r.l.r.l.l.l.r.r.l.r.r.r.r.r.l.r.ok := by
  apply Work.checked _ 0x6cd8d9b0db1c39367361b361b63c1c8d9b61b3706d361ce1cda369b60d9b36839b1b60e4367474e86e36d06cd6b0e6c1cd8ec1b35a3671b36c6e0366c6cd7380d9ad61cda0db1e06b66c336b8c6c35b466b99b0d836c6c399a6cd9c1b4d9b1b60db3606b4d9a39c6b361b366c06cd9ac366b606d8ec0359b3636c1b66c6cd81d38e4d69b46e4e81b873363670f18d9b61b38734d872371d86cf06e6361b386cda35cc6e70371b368366d87360ec700
  decide +kernel

theorem part_llrlrrrrrrlrlllrrlrrrrrl : start.l.l.r.l.r.r.r.r.r.r.l.r.l.l.l.r.r.l.r.r.r.r.r.l.ok :=
  Work.join start.l.l.r.l.r.r.r.r.r.r.l.r.l.l.l.r.r.l.r.r.r.r.r.l (by decide +kernel) part_llrlrrrrrrlrlllrrlrrrrrll part_llrlrrrrrrlrlllrrlrrrrrlr

theorem part_llrlrrrrrrlrlllrrlrrrrrr : start.l.l.r.l.r.r.r.r.r.r.l.r.l.l.l.r.r.l.r.r.r.r.r.r.ok := by
  apply Work.checked _ 0x1acd56a9b38cb71c646b34cd9c69371b61b86ce1c9b366c36730db1c3906ce56a3635a9b332d999037a1c6cc6ad9c5a8d9c66a73366c35ce0e639b46e10da9acda6c67320db46d80
  decide +kernel

theorem part_llrlrrrrrrlrlllrrlrrrrr : start.l.l.r.l.r.r.r.r.r.r.l.r.l.l.l.r.r.l.r.r.r.r.r.ok :=
  Work.join start.l.l.r.l.r.r.r.r.r.r.l.r.l.l.l.r.r.l.r.r.r.r.r (by decide +kernel) part_llrlrrrrrrlrlllrrlrrrrrl part_llrlrrrrrrlrlllrrlrrrrrr

theorem part_llrlrrrrrrlrlllrrlrrrr : start.l.l.r.l.r.r.r.r.r.r.l.r.l.l.l.r.r.l.r.r.r.r.ok :=
  Work.join start.l.l.r.l.r.r.r.r.r.r.l.r.l.l.l.r.r.l.r.r.r.r (by decide +kernel) part_llrlrrrrrrlrlllrrlrrrrl part_llrlrrrrrrlrlllrrlrrrrr

theorem part_llrlrrrrrrlrlllrrlrrr : start.l.l.r.l.r.r.r.r.r.r.l.r.l.l.l.r.r.l.r.r.r.ok :=
  Work.join start.l.l.r.l.r.r.r.r.r.r.l.r.l.l.l.r.r.l.r.r.r (by decide +kernel) part_llrlrrrrrrlrlllrrlrrrl part_llrlrrrrrrlrlllrrlrrrr

theorem part_llrlrrrrrrlrlllrrlrr : start.l.l.r.l.r.r.r.r.r.r.l.r.l.l.l.r.r.l.r.r.ok :=
  Work.join start.l.l.r.l.r.r.r.r.r.r.l.r.l.l.l.r.r.l.r.r (by decide +kernel) part_llrlrrrrrrlrlllrrlrrl part_llrlrrrrrrlrlllrrlrrr

theorem part_llrlrrrrrrlrlllrrlr : start.l.l.r.l.r.r.r.r.r.r.l.r.l.l.l.r.r.l.r.ok :=
  Work.join start.l.l.r.l.r.r.r.r.r.r.l.r.l.l.l.r.r.l.r (by decide +kernel) part_llrlrrrrrrlrlllrrlrl part_llrlrrrrrrlrlllrrlrr

theorem part_llrlrrrrrrlrlllrrl : start.l.l.r.l.r.r.r.r.r.r.l.r.l.l.l.r.r.l.ok :=
  Work.join start.l.l.r.l.r.r.r.r.r.r.l.r.l.l.l.r.r.l (by decide +kernel) part_llrlrrrrrrlrlllrrll part_llrlrrrrrrlrlllrrlr

theorem part_llrlrrrrrrlrlllrrrll : start.l.l.r.l.r.r.r.r.r.r.l.r.l.l.l.r.r.r.l.l.ok := by
  apply Work.checked _ 0x1db17a7423b32d990eb4756a0c
  decide +kernel

theorem part_llrlrrrrrrlrlllrrrlrl : start.l.l.r.l.r.r.r.r.r.r.l.r.l.l.l.r.r.r.l.r.l.ok := by
  apply Work.checked _ 0x6cd69a8d9acd0
  decide +kernel

theorem part_llrlrrrrrrlrlllrrrlrrl : start.l.l.r.l.r.r.r.r.r.r.l.r.l.l.l.r.r.r.l.r.r.l.ok := by
  apply Work.checked _ 0x1b636c2d36c6d85c8d9ad86cd685cec26cd9b0d9ad0bc6d8439c5a6d8da2d91b368e6c2db1e1366b46cd685b636c20
  decide +kernel

theorem part_llrlrrrrrrlrlllrrrlrrrl : start.l.l.r.l.r.r.r.r.r.r.l.r.l.l.l.r.r.r.l.r.r.r.l.ok := by
  apply Work.checked _ 0x6cd8e6d1b836c7836635c9ad1b4d9ac366d81b3636c1e3b51e0ec780d9dc1d631ae3a781ad63569b38b990da6cd5a06cd69d3350d9b06d356e7039b436a6ab6717321cdaa1cd8db01ae3371b18e5cd88d6b1ab9a31cd6b039ce1d9c1ad986b8cdc6c63a66cda3036674e8e713974e06ce5a6c0d9c5a74e9e0e1ad71366c78e1ba7601ab539c5a738b435a9ab4e65a06cd69b0d9b00
  decide +kernel

theorem part_llrlrrrrrrlrlllrrrlrrrr : start.l.l.r.l.r.r.r.r.r.r.l.r.l.l.l.r.r.r.l.r.r.r.r.ok := by
  apply Work.checked _ 0x6b9366e0da6b399686cd6b0366cd87360e71ea38f1c0dce1e1b1b71361ccec368db361e1ad06cda6366c1bab51d5a83b1d80d6c73636c1b5a736073339c686ad638d9b1b361b0d6b1acd9a306e3c70db4dc0d6738d0da6cd8e6c1d69b341b8e36366c73806d3635aa6d474e29b38da9d03674b53974c0738b4d6b1e8f06c397389cd370e4da74f00e55cca66cd8e6c32e714da6d19763b0a1ad533c715aa6cd8ae714072b66b45371728d96c6b646ad68c9b3635a9ad9035b196b4e6c326b7146b35a8b669b3619359ad1d320d9ad19c6b46d4db1d83ada0d99b8c1cd39b0b635ac359b34763b0769b41ce339c606cda68d9b00
  decide +kernel

theorem part_llrlrrrrrrlrlllrrrlrrr : start.l.l.r.l.r.r.r.r.r.r.l.r.l.l.l.r.r.r.l.r.r.r.ok :=
  Work.join start.l.l.r.l.r.r.r.r.r.r.l.r.l.l.l.r.r.r.l.r.r.r (by decide +kernel) part_llrlrrrrrrlrlllrrrlrrrl part_llrlrrrrrrlrlllrrrlrrrr

theorem part_llrlrrrrrrlrlllrrrlrr : start.l.l.r.l.r.r.r.r.r.r.l.r.l.l.l.r.r.r.l.r.r.ok :=
  Work.join start.l.l.r.l.r.r.r.r.r.r.l.r.l.l.l.r.r.r.l.r.r (by decide +kernel) part_llrlrrrrrrlrlllrrrlrrl part_llrlrrrrrrlrlllrrrlrrr

theorem part_llrlrrrrrrlrlllrrrlr : start.l.l.r.l.r.r.r.r.r.r.l.r.l.l.l.r.r.r.l.r.ok :=
  Work.join start.l.l.r.l.r.r.r.r.r.r.l.r.l.l.l.r.r.r.l.r (by decide +kernel) part_llrlrrrrrrlrlllrrrlrl part_llrlrrrrrrlrlllrrrlrr

theorem part_llrlrrrrrrlrlllrrrl : start.l.l.r.l.r.r.r.r.r.r.l.r.l.l.l.r.r.r.l.ok :=
  Work.join start.l.l.r.l.r.r.r.r.r.r.l.r.l.l.l.r.r.r.l (by decide +kernel) part_llrlrrrrrrlrlllrrrll part_llrlrrrrrrlrlllrrrlr

theorem part_llrlrrrrrrlrlllrrrr : start.l.l.r.l.r.r.r.r.r.r.l.r.l.l.l.r.r.r.r.ok := by
  apply Work.checked _ 0x1cce6398b66c736a3707363706cc366731b4cd5732b54399b5381b8e35c76073ce0eb1c35c74eb40d6732d46c6e38ae6536c6c725cd8f0c86b58cd69ce2e51b0369cad6c61cda86d4ce556d38cb50e66e54d803665cce63989b366730e5ae4366731b4d6ad0e6d0db1c1b63c36c786d8e00d5e38b46d8f0b4d9b4736173c21b53959b638b990366cd61b35b03db11ecc873c18
  decide +kernel

theorem part_llrlrrrrrrlrlllrrr : start.l.l.r.l.r.r.r.r.r.r.l.r.l.l.l.r.r.r.ok :=
  Work.join start.l.l.r.l.r.r.r.r.r.r.l.r.l.l.l.r.r.r (by decide +kernel) part_llrlrrrrrrlrlllrrrl part_llrlrrrrrrlrlllrrrr

theorem part_llrlrrrrrrlrlllrr : start.l.l.r.l.r.r.r.r.r.r.l.r.l.l.l.r.r.ok :=
  Work.join start.l.l.r.l.r.r.r.r.r.r.l.r.l.l.l.r.r (by decide +kernel) part_llrlrrrrrrlrlllrrl part_llrlrrrrrrlrlllrrr

theorem part_llrlrrrrrrlrlllr : start.l.l.r.l.r.r.r.r.r.r.l.r.l.l.l.r.ok :=
  Work.join start.l.l.r.l.r.r.r.r.r.r.l.r.l.l.l.r (by decide +kernel) part_llrlrrrrrrlrlllrl part_llrlrrrrrrlrlllrr

theorem part_llrlrrrrrrlrlll : start.l.l.r.l.r.r.r.r.r.r.l.r.l.l.l.ok :=
  Work.join start.l.l.r.l.r.r.r.r.r.r.l.r.l.l.l (by decide +kernel) part_llrlrrrrrrlrllll part_llrlrrrrrrlrlllr

theorem part_llrlrrrrrrlrllrl : start.l.l.r.l.r.r.r.r.r.r.l.r.l.l.r.l.ok := by
  apply Work.checked _ 0x6d8dc2b5366c73615ca367386cd8578db0a6ce70d9b0adb1b36143956a6d8dc2b651cd8f0adb1c5366c6cd856d8db0a0
  decide +kernel

theorem part_llrlrrrrrrlrllrrlllll : start.l.l.r.l.r.r.r.r.r.r.l.r.l.l.r.r.l.l.l.l.l.ok := by
  apply Work.checked _ 0x6b535a3956d8e29b38bb1c50d9ad35a0
  decide +kernel

theorem part_llrlrrrrrrlrllrrllllrl : start.l.l.r.l.r.r.r.r.r.r.l.r.l.l.r.r.l.l.l.l.r.l.ok := by
  apply Work.checked _ 0x6cdb0e6c34d9b61cd8635a6b46ad35686d68d69ad069ad366c369ab5830d69ab51cae64e65cc86d8d9ad07386cd68d96a732d436c6cd5a0e61ab53568d974c9ae6435a6b51ab535a8398d69ad1ccb64e65b21acd63569ab41cc0dc716e389b36c39b0cd9b4736186cdb0e6c34d9b61cd86366b46cd86cdb41b1b35a366b4366d68340
  decide +kernel

theorem part_llrlrrrrrrlrllrrllllrrl : start.l.l.r.l.r.r.r.r.r.r.l.r.l.l.r.r.l.l.l.l.r.r.l.ok := by
  apply Work.checked _ 0x1ad36c70d9b346d8e0d69ad1ad35cc874da3a6d06ce8da369b399839c6c7360d9b86d80d9b46cdb30738e706d36366d0d9d81b6636b0eb1c366d474e0d96ccd26cd8b5b1a46b2d9a4d9ac6d8d621ad4d6b32369b2d900
  decide +kernel

theorem part_llrlrrrrrrlrllrrllllrrr : start.l.l.r.l.r.r.r.r.r.r.l.r.l.l.r.r.l.l.l.l.r.r.r.ok := by
  apply Work.checked _ 0x1ad4d5a8d5a9b38dc6c435a6b51b4d5a836c7986d86b53669b36341ce8d8ec6b06ce6e439b0399b389b366b41b3669ad83b41ab5367388d9b389b66b01b8cb71b19366c5b3632359ac5b34e6c3626cd8b5ac643573273367186c6ccb66c64d9b16cd8c80d9c6b4da1b366c72d81b366c6cd83ad606d3673235b6361b666c0734b66c69359ac5b34d9b0db1c30d696b58e46d636a3716d60d9c6c6ccd8435a9b2d9c691b635a5b39881d6b0e3936ccd61d8762365b1b2d91ab5365a89b36365b26ad906cd3668d9b16b4e86b2d9c4366cd8e67301b6362d99cd1cc4d66b46b35688d9b1b2d86ae35689b36365cc6cb6400
  decide +kernel

theorem part_llrlrrrrrrlrllrrllllrr : start.l.l.r.l.r.r.r.r.r.r.l.r.l.l.r.r.l.l.l.l.r.r.ok :=
  Work.join start.l.l.r.l.r.r.r.r.r.r.l.r.l.l.r.r.l.l.l.l.r.r (by decide +kernel) part_llrlrrrrrrlrllrrllllrrl part_llrlrrrrrrlrllrrllllrrr

theorem part_llrlrrrrrrlrllrrllllr : start.l.l.r.l.r.r.r.r.r.r.l.r.l.l.r.r.l.l.l.l.r.ok :=
  Work.join start.l.l.r.l.r.r.r.r.r.r.l.r.l.l.r.r.l.l.l.l.r (by decide +kernel) part_llrlrrrrrrlrllrrllllrl part_llrlrrrrrrlrllrrllllrr

theorem part_llrlrrrrrrlrllrrllll : start.l.l.r.l.r.r.r.r.r.r.l.r.l.l.r.r.l.l.l.l.ok :=
  Work.join start.l.l.r.l.r.r.r.r.r.r.l.r.l.l.r.r.l.l.l.l (by decide +kernel) part_llrlrrrrrrlrllrrlllll part_llrlrrrrrrlrllrrllllr

theorem part_llrlrrrrrrlrllrrlllr : start.l.l.r.l.r.r.r.r.r.r.l.r.l.l.r.r.l.l.l.r.ok := by
  apply Work.checked _ 0x1b8e70d9b0da6b46d365a1b36366b03a669b8d86cb53568d96cd89b6835a6ad1ab4d6c80d726d1ae4da1b2d935a365b26b640d9b61d386e39c1b36361b5368da6cc369b46cd8366c6cd81ce3639c6c36369ac6ccdb06d36366c1b36366c0366c6b86adc35a1b3639b0e6d1d36a1b2dc06cce635c9b1ae4da06cd8e70e6c7361b360d66cc6d36a36c70e7473a03671b4e1b3635c9b4035729b946ccb5b26c4e96d3886cf29d40
  decide +kernel

theorem part_llrlrrrrrrlrllrrlll : start.l.l.r.l.r.r.r.r.r.r.l.r.l.l.r.r.l.l.l.ok :=
  Work.join start.l.l.r.l.r.r.r.r.r.r.l.r.l.l.r.r.l.l.l (by decide +kernel) part_llrlrrrrrrlrllrrllll part_llrlrrrrrrlrllrrlllr

theorem part_llrlrrrrrrlrllrrllr : start.l.l.r.l.r.r.r.r.r.r.l.r.l.l.r.r.l.l.r.ok := by
  apply Work.checked _ 0x7336366c6e0d99cc6e39c366c0dccd36c71cc0d99b336c6c1b59b340d5a9b8e2dc711ab5366e1cc69b39c398e41b5a36a6e5039b46b953665e2a1b3740ecc76d86c1b36366d0e71ce0e56cd8db01ad9b1c7383969b36366dc6c0d9b1b01d3c8ecc76c7037586b9b1b01b8e2dc71366d873619b3636c30d9b1b1a6cd8d8c6cd68d6a6ccb664366d836c70d6b1ad3997321b366b41e303569b8cbc646ad4e6c6c66cd8d881b4d68e55e2a78ab6c7143673680
  decide +kernel

theorem part_llrlrrrrrrlrllrrll : start.l.l.r.l.r.r.r.r.r.r.l.r.l.l.r.r.l.l.ok :=
  Work.join start.l.l.r.l.r.r.r.r.r.r.l.r.l.l.r.r.l.l (by decide +kernel) part_llrlrrrrrrlrllrrlll part_llrlrrrrrrlrllrrllr

theorem part_llrlrrrrrrlrllrrlrl : start.l.l.r.l.r.r.r.r.r.r.l.r.l.l.r.r.l.r.l.ok := by
  apply Work.checked _ 0x1b36366c365b1ab643669b346cdb0d96c0d99cc6e36d0d9b06d39c7386e3700d65b4c738d8d9b1b61c86cd8d6c6b435b1b36366c0399732736370cdb1b861cd8e339b1c4d9b61b3619b36c39b0c1b356a356a6e32dc710369ab46ae54d9c5ca86ce6d03666b1b6386b4e69b0dc706cb66c39b1b8366b1b3639b06d8e06cda369b4365cda0e671cce1cd8db0369b46d3b07368da706b5365a8d96a6ce366c4366d19ad4d5a8074e4da72366c6e386b4e6c6c398359b8c76371c1b8e6c365b0d71b1cce1b6380732e539b1b866e388d9b1b619cd8dc26d8d9ab4366d83366b61b36860d5a732e51b32e64e6c6e19cd8dc206d6356a6ad43673680
  decide +kernel

theorem part_llrlrrrrrrlrllrrlrr : start.l.l.r.l.r.r.r.r.r.r.l.r.l.l.r.r.l.r.r.ok := by
  apply Work.checked _ 0x1b6399b1ad390d66d8d86b4d9b1b360366d1b366d8d80d69cad46ad4dc716e3886d8d6b40d9cda1b360da71d3936721db1b0ee3835b63875b46d01ad9c39d1e4dc81ad5a3569b8e2e64369b5681b366b4366c0
  decide +kernel

theorem part_llrlrrrrrrlrllrrlr : start.l.l.r.l.r.r.r.r.r.r.l.r.l.l.r.r.l.r.ok :=
  Work.join start.l.l.r.l.r.r.r.r.r.r.l.r.l.l.r.r.l.r (by decide +kernel) part_llrlrrrrrrlrllrrlrl part_llrlrrrrrrlrllrrlrr

theorem part_llrlrrrrrrlrllrrl : start.l.l.r.l.r.r.r.r.r.r.l.r.l.l.r.r.l.ok :=
  Work.join start.l.l.r.l.r.r.r.r.r.r.l.r.l.l.r.r.l (by decide +kernel) part_llrlrrrrrrlrllrrll part_llrlrrrrrrlrllrrlr

theorem part_llrlrrrrrrlrllrrrllll : start.l.l.r.l.r.r.r.r.r.r.l.r.l.l.r.r.r.l.l.l.l.ok := by
  apply Work.checked _ 0x72e5368d5b29ad51ad936c89ad936c8da9b443699b4e8da713a5ce20
  decide +kernel

theorem part_llrlrrrrrrlrllrrrlllrlll : start.l.l.r.l.r.r.r.r.r.r.l.r.l.l.r.r.r.l.l.l.r.l.l.l.ok := by
  apply Work.checked _ 0x1b362e66c73361359ac5b34d62365acd626cb66c4366c5ccd8e66c26cd2d66b11b2d9b1365b3620
  decide +kernel

theorem part_llrlrrrrrrlrllrrrlllrllrl : start.l.l.r.l.r.r.r.r.r.r.l.r.l.l.r.r.r.l.l.l.r.l.l.r.l.ok := by
  apply Work.checked _ 0x1ad6365b26b6436b356839b34d9b0760d5a6cb51b3626cd96a6b641b4d9731b2d90dacd6035ac696cd8e6730d89b362d66cd191b670d62d9a74cd86d8ec139c72e86b4d5a21acd9a34b99cc6cce61b13665b34d9b0c8d6b1ce174cd8e99cc3b1d09ce36c2d66cd1cc40
  decide +kernel

theorem part_llrlrrrrrrlrllrrrlllrllrr : start.l.l.r.l.r.r.r.r.r.r.l.r.l.l.r.r.r.l.l.l.r.l.l.r.r.ok := by
  apply Work.checked _ 0x1b362d99b3476384d71cb91b3588e65d31b38b991acdb0d66d826cd8d9c5cc9ad9c40d9b16cd366c3989b8d8b5ac6c46e6362d66cc6d8e139672e46cd620da71cc73a3986d8ec19ad35a35a6d0d9b16b4d68366c6d84733a70e70b5a746ce1ad368d6741d8e18733639c730d9b1b360e4d69b46d3c86b4d68d69b41b35a366c30d9cc6cd85b38e6359d1ce0d9b1b60e41b36366c3716d3686b90d6c6d38e98e71b4e0369b45b4e26b4da2da6c4399b1ce3986cd8db0726b4d68da74369ad1b368366c6cd861cce98d9b0b674731ad368d9d06cd8db0680
  decide +kernel

theorem part_llrlrrrrrrlrllrrrlllrllr : start.l.l.r.l.r.r.r.r.r.r.l.r.l.l.r.r.r.l.l.l.r.l.l.r.ok :=
  Work.join start.l.l.r.l.r.r.r.r.r.r.l.r.l.l.r.r.r.l.l.l.r.l.l.r (by decide +kernel) part_llrlrrrrrrlrllrrrlllrllrl part_llrlrrrrrrlrllrrrlllrllrr

theorem part_llrlrrrrrrlrllrrrlllrll : start.l.l.r.l.r.r.r.r.r.r.l.r.l.l.r.r.r.l.l.l.r.l.l.ok :=
  Work.join start.l.l.r.l.r.r.r.r.r.r.l.r.l.l.r.r.r.l.l.l.r.l.l (by decide +kernel) part_llrlrrrrrrlrllrrrlllrlll part_llrlrrrrrrlrllrrrlllrllr

theorem part_llrlrrrrrrlrllrrrlllrlr : start.l.l.r.l.r.r.r.r.r.r.l.r.l.l.r.r.r.l.l.l.r.l.r.ok := by
  apply Work.checked _ 0x6ccb66c64d9b16cd8c8d9b16cce63626cd8b6990d5cc9ccd9c61b1b32d9b1a4d9b16cd8d20e6c6e1b3636c1ad8d9b1b3607334d9c6c1b34d9b0d9ce1b360e6cd8d9b0369b1b386d368d9c0738d993671cd8d7035cce4366c6cd8db06d366c6cd81cce4da6c6ce01b39729b90d9b0366c5b326cd9b11ad6365b26b6436cd681b362db19365b3623569ab51b3626cd69ad406b35a32d9b1b36193656cd68a35ac65b36366c326cd8b59ad190d69cd866cd8e5b0c6d8cd69b36186c6b3668cb66c6cd864d996cd366c320365acd626cb5a91b2d9365b21b2d66b1365ad2365b26cb640
  decide +kernel

theorem part_llrlrrrrrrlrllrrrlllrl : start.l.l.r.l.r.r.r.r.r.r.l.r.l.l.r.r.r.l.l.l.r.l.ok :=
  Work.join start.l.l.r.l.r.r.r.r.r.r.l.r.l.l.r.r.r.l.l.l.r.l (by decide +kernel) part_llrlrrrrrrlrllrrrlllrll part_llrlrrrrrrlrllrrrlllrlr

theorem part_llrlrrrrrrlrllrrrlllrrll : start.l.l.r.l.r.r.r.r.r.r.l.r.l.l.r.r.r.l.l.l.r.r.l.l.ok := by
  apply Work.checked _ 0x6cd8b9c731ce398635a5b34d9a2365acd626cb66c4366c5ce398e71cc31ad2d99b311b2d66b1365b3620
  decide +kernel

theorem part_llrlrrrrrrlrllrrrlllrrlrl : start.l.l.r.l.r.r.r.r.r.r.l.r.l.l.r.r.r.l.l.l.r.r.l.r.l.ok := by
  apply Work.checked _ 0x1b366c6cb60db436b366870d6b1b2d935b21b59ab41b399b1b2d836d0366b16cd399b0e9c1ae35a35a6ad11b38b69c36716ce23666cd86ccd9b0399ce1b38b5a6d0d5b36206b58d2d9b1cce986c8d9b16b3668c8db386b16cd8e99b0d6c6d9072e8e5c8d5a6ad440
  decide +kernel
