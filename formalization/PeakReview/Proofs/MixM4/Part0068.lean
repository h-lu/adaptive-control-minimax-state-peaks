module

public import PeakReview.Proofs.MixM4.Part0067

/-! Mixed root 4, leaves 1336313 through 1355976 of the proposed subdivision.
The unsigned trace checks both children even if an earlier guard could have closed their parent. -/

@[expose] public section

namespace StatePeaks.Proof.Mesh.Fast.M4

set_option maxHeartbeats 40000000
set_option maxRecDepth 32768

theorem part_lrlllrrlrrrrlrrlr : start.l.r.l.l.l.r.r.l.r.r.r.r.l.r.r.l.r.ok := by
  apply Work.checked _ 0x769c4db2cecd8366c9db603ac766cc0d9d8e61e50363ac58
  decide +kernel

theorem part_lrlllrrlrrrrlrrl : start.l.r.l.l.l.r.r.l.r.r.r.r.l.r.r.l.ok :=
  Work.join start.l.r.l.l.l.r.r.l.r.r.r.r.l.r.r.l (by decide +kernel) part_lrlllrrlrrrrlrrll part_lrlllrrlrrrrlrrlr

theorem part_lrlllrrlrrrrlrrrll : start.l.r.l.l.l.r.r.l.r.r.r.r.l.r.r.r.l.l.ok := by
  apply Work.checked _ 0x1d3ad0e7434d36d61b66b41cf41c8db1e46ccd39939b1ce1b886b58d69ce3074e927331b5a39c738726b9835a73346ce70e786395b8d680ea792ea1d4d6cccc0dc7035b31b47326d36b0db19b30738ec35c9b39c1ad9c0dc6b4dc0d9b346d84d9c6d8f0ec1cce8dcc6d86e6074e366c6d839b60d9b3361cdb0036b61b68726a6ab59a365b31ce3c360d5a6e50e9d4c4ea7461b6368e64d9c6b398d6c1b8d6c1b536c20
  decide +kernel

theorem part_lrlllrrlrrrrlrrrlrl : start.l.r.l.l.l.r.r.l.r.r.r.r.l.r.r.r.l.r.l.ok := by
  apply Work.checked _ 0x7368dd0d39b44dc6d1a39a763b073a3c1b639a70d9b41b535ab50dc0d9ad36c1b61adc26cdb1c366d38366ce86ad6035ab4db226ab664d69ae60e5ad89cb64e5b36035b46ba0d5b29ad3671a11e2bb361b86b66c35cd81b2d8ecc0d9c5b326b8b5c46d8b5b1397486b4d68d95aa0db1c73366c35ce074e3b627660738dc3674c6b686d8dc0e671b1b36363966a00
  decide +kernel

theorem part_lrlllrrlrrrrlrrrlrr : start.l.r.l.l.l.r.r.l.r.r.r.r.l.r.r.r.l.r.r.ok := by
  apply Work.checked _ 0x6cec3675c0e71d3cc0db1ace1cd83a746d5a1b0e6ad1cdad06cd9c1acd9d0db80e99dc6c3a1e2736635b60ecd1cd67380eb1d681b332e664d6c716cd8dc23596cd89acb66c4356b46b506b398d9c6d86cd8366b473398d9b1b360366d1ccd9399b360371ce1ad35b0dcc6e06cda6cc0366c7361b3b83676074f0e7439b61cd701b3a70db06d8d8db61b836c6d86b9c36c06b66e0ecc3ad87b303b319b9c6c3a0d5b361e6366c6b6072b70ecd86cd8da072d6b0ecd8dc6d80f16d874d9b1cce700395b389ab69c46b6362d9b1b84da716cd8db0874e8d729ae5036b473398d9b0735a6cd81b5a399cc6ce3670371ad399cc0738d9b361bb0366d8e0e71b399c396d81b8dad1b800
  decide +kernel

theorem part_lrlllrrlrrrrlrrrlr : start.l.r.l.l.l.r.r.l.r.r.r.r.l.r.r.r.l.r.ok :=
  Work.join start.l.r.l.l.l.r.r.l.r.r.r.r.l.r.r.r.l.r (by decide +kernel) part_lrlllrrlrrrrlrrrlrl part_lrlllrrlrrrrlrrrlrr

theorem part_lrlllrrlrrrrlrrrl : start.l.r.l.l.l.r.r.l.r.r.r.r.l.r.r.r.l.ok :=
  Work.join start.l.r.l.l.l.r.r.l.r.r.r.r.l.r.r.r.l (by decide +kernel) part_lrlllrrlrrrrlrrrll part_lrlllrrlrrrrlrrrlr

theorem part_lrlllrrlrrrrlrrrr : start.l.r.l.l.l.r.r.l.r.r.r.r.l.r.r.r.r.ok := by
  apply Work.checked _ 0x1dc64cdd8e39e0dcc1e43937326b63a6c3670db846b671b8730db1b361b639b07366ce0e9b6806d35b0e750e98e9ae1d9704eb61d87668ecd81e636e0dd0793b0cd66d386cd8d8d9c703a6ada1d9b1b1ce0078f0d8d7384e95b8ea20
  decide +kernel

theorem part_lrlllrrlrrrrlrrr : start.l.r.l.l.l.r.r.l.r.r.r.r.l.r.r.r.ok :=
  Work.join start.l.r.l.l.l.r.r.l.r.r.r.r.l.r.r.r (by decide +kernel) part_lrlllrrlrrrrlrrrl part_lrlllrrlrrrrlrrrr

theorem part_lrlllrrlrrrrlrr : start.l.r.l.l.l.r.r.l.r.r.r.r.l.r.r.ok :=
  Work.join start.l.r.l.l.l.r.r.l.r.r.r.r.l.r.r (by decide +kernel) part_lrlllrrlrrrrlrrl part_lrlllrrlrrrrlrrr

theorem part_lrlllrrlrrrrlr : start.l.r.l.l.l.r.r.l.r.r.r.r.l.r.ok :=
  Work.join start.l.r.l.l.l.r.r.l.r.r.r.r.l.r (by decide +kernel) part_lrlllrrlrrrrlrl part_lrlllrrlrrrrlrr

theorem part_lrlllrrlrrrrl : start.l.r.l.l.l.r.r.l.r.r.r.r.l.ok :=
  Work.join start.l.r.l.l.l.r.r.l.r.r.r.r.l (by decide +kernel) part_lrlllrrlrrrrll part_lrlllrrlrrrrlr

theorem part_lrlllrrlrrrrr : start.l.r.l.l.l.r.r.l.r.r.r.r.r.ok := by
  apply Work.checked _ 0x78b2d96b653a29d42
  decide +kernel

theorem part_lrlllrrlrrrr : start.l.r.l.l.l.r.r.l.r.r.r.r.ok :=
  Work.join start.l.r.l.l.l.r.r.l.r.r.r.r (by decide +kernel) part_lrlllrrlrrrrl part_lrlllrrlrrrrr

theorem part_lrlllrrlrrr : start.l.r.l.l.l.r.r.l.r.r.r.ok :=
  Work.join start.l.r.l.l.l.r.r.l.r.r.r (by decide +kernel) part_lrlllrrlrrrl part_lrlllrrlrrrr

theorem part_lrlllrrlrr : start.l.r.l.l.l.r.r.l.r.r.ok :=
  Work.join start.l.r.l.l.l.r.r.l.r.r (by decide +kernel) part_lrlllrrlrrl part_lrlllrrlrrr

theorem part_lrlllrrlr : start.l.r.l.l.l.r.r.l.r.ok :=
  Work.join start.l.r.l.l.l.r.r.l.r (by decide +kernel) part_lrlllrrlrl part_lrlllrrlrr

theorem part_lrlllrrl : start.l.r.l.l.l.r.r.l.ok :=
  Work.join start.l.r.l.l.l.r.r.l (by decide +kernel) part_lrlllrrll part_lrlllrrlr

theorem part_lrlllrrrl : start.l.r.l.l.l.r.r.r.l.ok := by
  apply Work.checked _ 0x6b54ea39d434b67196b8c9d36a4dd236a6d97223a742da746b5a1ce11cab54e9b99255b52a1b56a24a
  decide +kernel

theorem part_lrlllrrrrl : start.l.r.l.l.l.r.r.r.r.l.ok := by
  apply Work.checked _ 0x1
  decide +kernel

theorem part_lrlllrrrrrl : start.l.r.l.l.l.r.r.r.r.r.l.ok := by
  apply Work.checked _ 0x1
  decide +kernel

theorem part_lrlllrrrrrrlll : start.l.r.l.l.l.r.r.r.r.r.r.l.l.l.ok := by
  apply Work.checked _ 0x1bb0ad4d95acd91b38d39723c71a15b4a356a6d68ad6ab142
  decide +kernel

theorem part_lrlllrrrrrrllr : start.l.r.l.l.l.r.r.r.r.r.r.l.l.r.ok := by
  apply Work.checked _ 0x1cd35a3b33983b1a6cd6c1d371b1ad980d9cda1e9ae6035b3586ae8d96e0e6676606b68d69b50356ca72d9c46b8b65b3186d38366b4d61adb1a1ad366c7306cd70ec35b035b31d1b4cf1e1ce0db3636073b2386b4d5cd8356cc399b273366c0e9d986ce8d8dc4d9b1b1ccd6c6c03a6cb5a1d99b881b36370f1c3535c6e1cec1cda361b330db1c6cd8d9cc1b26d370dc6d0dc6e1b8dc0db1b03999ad1b8d8d7306adc61b370d8dc4d761b361cdb0e703a719cda36036a7919e8e34e7a1ce0d1b64b6d1e1a60d669b3635b0e66c1b3639c7386b4d9c06b3636c71c9ce366c06b34d726ce706b358366b4d600dc56ab6529ab6629ad99c9cc9ab64dc9d1856b399c8a0
  decide +kernel

theorem part_lrlllrrrrrrll : start.l.r.l.l.l.r.r.r.r.r.r.l.l.ok :=
  Work.join start.l.r.l.l.l.r.r.r.r.r.r.l.l (by decide +kernel) part_lrlllrrrrrrlll part_lrlllrrrrrrllr

theorem part_lrlllrrrrrrlr : start.l.r.l.l.l.r.r.r.r.r.r.l.r.ok := by
  apply Work.checked _ 0x6b63a33729e29aec772144
  decide +kernel

theorem part_lrlllrrrrrrl : start.l.r.l.l.l.r.r.r.r.r.r.l.ok :=
  Work.join start.l.r.l.l.l.r.r.r.r.r.r.l (by decide +kernel) part_lrlllrrrrrrll part_lrlllrrrrrrlr

theorem part_lrlllrrrrrrr : start.l.r.l.l.l.r.r.r.r.r.r.r.ok := by
  apply Work.checked _ 0x73ad9838ed136719ac6ce8e6c36351aad95875235b31da16b2d34d6ac7561ae707638733c31b3343572b5343ad10
  decide +kernel

theorem part_lrlllrrrrrr : start.l.r.l.l.l.r.r.r.r.r.r.ok :=
  Work.join start.l.r.l.l.l.r.r.r.r.r.r (by decide +kernel) part_lrlllrrrrrrl part_lrlllrrrrrrr

theorem part_lrlllrrrrr : start.l.r.l.l.l.r.r.r.r.r.ok :=
  Work.join start.l.r.l.l.l.r.r.r.r.r (by decide +kernel) part_lrlllrrrrrl part_lrlllrrrrrr

theorem part_lrlllrrrr : start.l.r.l.l.l.r.r.r.r.ok :=
  Work.join start.l.r.l.l.l.r.r.r.r (by decide +kernel) part_lrlllrrrrl part_lrlllrrrrr

theorem part_lrlllrrr : start.l.r.l.l.l.r.r.r.ok :=
  Work.join start.l.r.l.l.l.r.r.r (by decide +kernel) part_lrlllrrrl part_lrlllrrrr

theorem part_lrlllrr : start.l.r.l.l.l.r.r.ok :=
  Work.join start.l.r.l.l.l.r.r (by decide +kernel) part_lrlllrrl part_lrlllrrr

theorem part_lrlllr : start.l.r.l.l.l.r.ok :=
  Work.join start.l.r.l.l.l.r (by decide +kernel) part_lrlllrl part_lrlllrr

theorem part_lrlll : start.l.r.l.l.l.ok :=
  Work.join start.l.r.l.l.l (by decide +kernel) part_lrllll part_lrlllr

theorem part_lrllr : start.l.r.l.l.r.ok := by
  apply Work.checked _ 0x74e795d5a8e8e6215e56928a
  decide +kernel

theorem part_lrll : start.l.r.l.l.ok :=
  Work.join start.l.r.l.l (by decide +kernel) part_lrlll part_lrllr

theorem part_lrlrll : start.l.r.l.r.l.l.ok := by
  apply Work.checked _ 0x1bb714f9c2dc416b6ca236ceb42b6a50d68d69d68ad0
  decide +kernel

theorem part_lrlrlrllll : start.l.r.l.r.l.r.l.l.l.l.ok := by
  apply Work.checked _ 0x1cb92da9ad45cd72a3136a9ad5196d2b99b193556ca8c8
  decide +kernel

theorem part_lrlrlrlllrlll : start.l.r.l.r.l.r.l.l.l.r.l.l.l.ok := by
  apply Work.checked _ 0x1
  decide +kernel

theorem part_lrlrlrlllrllrll : start.l.r.l.r.l.r.l.l.l.r.l.l.r.l.l.ok := by
  apply Work.checked _ 0x6ce35a5ac9b435b2365ad386b642d66c9cb92d4e59ac61ad36686b63566ac366b60636665ad8c9ab7146d8e2db1c4da87370d36d86c3367319b39c36c18f17896cd8ce6c7821ad36356a6c1b26ccd8cb64d69a65c8d6cc7169b4e2d0e66c69b398d9b069ae4dd831accda62d90d66ad46ad4d683690
  decide +kernel

theorem part_lrlrlrlllrllrlrll : start.l.r.l.r.l.r.l.l.l.r.l.l.r.l.r.l.l.ok := by
  apply Work.checked _ 0x6ce6359ac366c6b358369b1b31b630d6b46b5a1b0d9b1b1acd86cd9a359ac1ad36369b0d6b1d81b58dad90d660d9a6cc734e61b336c6366ce072d1cb91b36358d69b4346cd8d8d98d9c730d93666c36669b18366c6cd86cd8d9b06c76386d68dad0d86cd8d9ac366c6cd8399a36b4783ad1d686c1cce636730d9b1b360d35a35a6b46d361723699b4c733661ccd98e67306b1cb46b4d68d69ad0b980d9cc6b46b635a0
  decide +kernel

theorem part_lrlrlrlllrllrlrlrl : start.l.r.l.r.l.r.l.l.l.r.l.l.r.l.r.l.r.l.ok := by
  apply Work.checked _ 0x6e370d8d9b0
  decide +kernel

theorem part_lrlrlrlllrllrlrlrrl : start.l.r.l.r.l.r.l.l.l.r.l.l.r.l.r.l.r.r.l.ok := by
  apply Work.checked _ 0x1b3635a59ad435b1b35a0d6c6b3686e35b036c672365a733346b4e5b21b4cda6366cd073390e5a78b90d69d1b385a6b4d61ad35a39c6e0b4e669ad06b4b3596cc8d69d1b385a6cdb0dd0d36c78606d38e62d359b0d69ad1b36169ad360d66ad91b4e398b4dc719cc81b336366c1ce34d3b1c6c6c3999b2738d364369a6d346cd4da6a0d69b1b3606cd635a5ccd88d9b1ad64366c6ad51b3635a0366b61b86db0d866cd9a366c367386d831b2f8711acd5a8e5c969d8e398b671ce1835b1acd5aa0d9b46ad3596cc86d8d9b40d9c730da9a6b64e46cd36a686ce36a6c39c6d381b4e3983c735b05bd09b366c6cd834dd366840
  decide +kernel

theorem part_lrlrlrlllrllrlrlrrrl : start.l.r.l.r.l.r.l.l.l.r.l.l.r.l.r.l.r.r.r.l.ok := by
  apply Work.checked _ 0x1ad8d9ad0e70db1b3686db035a3669b4e46cd8738da6d0d9ce06b4365a739c2dda10d5a6c6ad356a1b2b537196b3306b6366d06cc6b4da396c35a6d0d9c6ce0d6986e370d359b361a0
  decide +kernel

theorem part_lrlrlrlllrllrlrlrrrrl : start.l.r.l.r.l.r.l.l.l.r.l.l.r.l.r.l.r.r.r.r.l.ok := by
  apply Work.checked _ 0x1cce635c8e6731ae60d8e731cd0da6c6d3616b4d8d9b0366c731cce61a9b36363586b4d358cd99b0366996e346ccb6686aad68d5b039731ae4738dc19b27334d687336399cc39c74e83635a4db1ad1b6361b636369b01b4ce62d371c66e8f0d0e5c9ad1ce8dc19b26cd9a36cd83667236b1d86b00e69d346cc734e68d9b40eb1d68731b61d38e1e33598e668763b0d8d8ec761b1b60e71b1ccc738d8e7181b36358d6c6b40d96a6b4738b646b3568d6c5ce39886cd8d96a366c6ab6640
  decide +kernel

theorem part_lrlrlrlllrllrlrlrrrrr : start.l.r.l.r.l.r.l.l.l.r.l.l.r.l.r.l.r.r.r.r.r.ok := by
  apply Work.checked _ 0x1ad2d8d6c35b1d1ad8e16b46ccd9c2d68369b46b2d935cc8359b1b4e398b4d66b41ad8d66ad90366d1d86d8e0d9c7386c6cc6da36c3636686cb64f1c6c6d3306e333536c6e19b30d6c9ce33641ad8e8da7036d1ad691b63686b6396cd236c6d40
  decide +kernel

theorem part_lrlrlrlllrllrlrlrrrr : start.l.r.l.r.l.r.l.l.l.r.l.l.r.l.r.l.r.r.r.r.ok :=
  Work.join start.l.r.l.r.l.r.l.l.l.r.l.l.r.l.r.l.r.r.r.r (by decide +kernel) part_lrlrlrlllrllrlrlrrrrl part_lrlrlrlllrllrlrlrrrrr

theorem part_lrlrlrlllrllrlrlrrr : start.l.r.l.r.l.r.l.l.l.r.l.l.r.l.r.l.r.r.r.ok :=
  Work.join start.l.r.l.r.l.r.l.l.l.r.l.l.r.l.r.l.r.r.r (by decide +kernel) part_lrlrlrlllrllrlrlrrrl part_lrlrlrlllrllrlrlrrrr

theorem part_lrlrlrlllrllrlrlrr : start.l.r.l.r.l.r.l.l.l.r.l.l.r.l.r.l.r.r.ok :=
  Work.join start.l.r.l.r.l.r.l.l.l.r.l.l.r.l.r.l.r.r (by decide +kernel) part_lrlrlrlllrllrlrlrrl part_lrlrlrlllrllrlrlrrr

theorem part_lrlrlrlllrllrlrlr : start.l.r.l.r.l.r.l.l.l.r.l.l.r.l.r.l.r.ok :=
  Work.join start.l.r.l.r.l.r.l.l.l.r.l.l.r.l.r.l.r (by decide +kernel) part_lrlrlrlllrllrlrlrl part_lrlrlrlllrllrlrlrr

theorem part_lrlrlrlllrllrlrl : start.l.r.l.r.l.r.l.l.l.r.l.l.r.l.r.l.ok :=
  Work.join start.l.r.l.r.l.r.l.l.l.r.l.l.r.l.r.l (by decide +kernel) part_lrlrlrlllrllrlrll part_lrlrlrlllrllrlrlr

theorem part_lrlrlrlllrllrlrr : start.l.r.l.r.l.r.l.l.l.r.l.l.r.l.r.r.ok := by
  apply Work.checked _ 0x6cd8db0d9c2d9b1d1b6384d9b0d9b1b36c1b36706d8d6c36d81cb1ad365b2366b50d9ab46cd683586b4e5a0e5c972d26d1b6363670b66c6d86d8e1357320d9c73174ce49ad86cd6c370db86c3366b46d86cd8db06366b06ad38d9c6cc5b633926d40da672366c6d86cd8db066c6b4d68d69b4361b36359ac366c6cd60e59ac35a6b46b35a1b074b92d8da6c6d38636731b61b3636c19ac6b6368d69b0c1b638e98b4d9b46e1a366c6cd86cd8db069e31b35a39b0d83566ac6d8e36c70b6369c731681b638da60
  decide +kernel

theorem part_lrlrlrlllrllrlr : start.l.r.l.r.l.r.l.l.l.r.l.l.r.l.r.ok :=
  Work.join start.l.r.l.r.l.r.l.l.l.r.l.l.r.l.r (by decide +kernel) part_lrlrlrlllrllrlrl part_lrlrlrlllrllrlrr

theorem part_lrlrlrlllrllrl : start.l.r.l.r.l.r.l.l.l.r.l.l.r.l.ok :=
  Work.join start.l.r.l.r.l.r.l.l.l.r.l.l.r.l (by decide +kernel) part_lrlrlrlllrllrll part_lrlrlrlllrllrlr

theorem part_lrlrlrlllrllrrl : start.l.r.l.r.l.r.l.l.l.r.l.l.r.r.l.ok := by
  apply Work.checked _ 0x6b4d8d5a9b0d4b566c9ab4d646c92
  decide +kernel

theorem part_lrlrlrlllrllrrrl : start.l.r.l.r.l.r.l.l.l.r.l.l.r.r.r.l.ok := by
  apply Work.checked _ 0x6cd32d369968dac7169b638b0d9b1a6ce635b066d346b4cd69b433669a6b4d80d6a6b51ab4d5a0d9b1cd1b0d9b1ad46b90d9996c6e1b38bc3986cdb0b9c366c1ad8d67386c3569b306cd8d636686cd8d8d68399b1b269b36346b4d2d685734a6b4a6b38ad94d9435b15a6cd2b46b5139c6e1c8e6731b361accd61ad34d8d66b06ccd9a3561b2b55a36c1b32b4d94d5626cce6350
  decide +kernel

theorem part_lrlrlrlllrllrrrrl : start.l.r.l.r.l.r.l.l.l.r.l.l.r.r.r.r.l.ok := by
  apply Work.checked _ 0x6cd8d9367386b358365a72d0d969b26cb64d9b06ae370399b1ac9ad33586ad9358366c659b36364c4d9b1b3586cd8d9b06b31b2d9366c35b26b60d874cec635b1acc399cc6b359835a71b386d38dc0d969b361ab4d9b06e306cd8e36c70b6366c6c6cd8d86399b1b6351b361a69acd8d635a340d9ac66cd98da0
  decide +kernel

theorem part_lrlrlrlllrllrrrrr : start.l.r.l.r.l.r.l.l.l.r.l.l.r.r.r.r.r.ok := by
  apply Work.checked _ 0x6cd3668d93666d8da1b39c0d635a35a6b46c9acd9a8d9cc1ad1ce34f1c0d66c6acd61ce26c9b36346acd8d59b0e64d9b18d9b1a0d996d326d1366cda1b361b39c35b066b1b35a36730d9ac6cd8339c706d8db0d696c6b60d9c6cd8366d86b635b0738d9b03b19c8db1b1b6360da6cc6b4b98e71b06cd4d9a86cd35b1ccd839a6cd906d8cec61b363639b1b01b33662db19d3135b2399b61b19b3639a368c6b640d9b467368e0
  decide +kernel

theorem part_lrlrlrlllrllrrrr : start.l.r.l.r.l.r.l.l.l.r.l.l.r.r.r.r.ok :=
  Work.join start.l.r.l.r.l.r.l.l.l.r.l.l.r.r.r.r (by decide +kernel) part_lrlrlrlllrllrrrrl part_lrlrlrlllrllrrrrr

theorem part_lrlrlrlllrllrrr : start.l.r.l.r.l.r.l.l.l.r.l.l.r.r.r.ok :=
  Work.join start.l.r.l.r.l.r.l.l.l.r.l.l.r.r.r (by decide +kernel) part_lrlrlrlllrllrrrl part_lrlrlrlllrllrrrr

theorem part_lrlrlrlllrllrr : start.l.r.l.r.l.r.l.l.l.r.l.l.r.r.ok :=
  Work.join start.l.r.l.r.l.r.l.l.l.r.l.l.r.r (by decide +kernel) part_lrlrlrlllrllrrl part_lrlrlrlllrllrrr

theorem part_lrlrlrlllrllr : start.l.r.l.r.l.r.l.l.l.r.l.l.r.ok :=
  Work.join start.l.r.l.r.l.r.l.l.l.r.l.l.r (by decide +kernel) part_lrlrlrlllrllrl part_lrlrlrlllrllrr

theorem part_lrlrlrlllrll : start.l.r.l.r.l.r.l.l.l.r.l.l.ok :=
  Work.join start.l.r.l.r.l.r.l.l.l.r.l.l (by decide +kernel) part_lrlrlrlllrlll part_lrlrlrlllrllr

theorem part_lrlrlrlllrlrl : start.l.r.l.r.l.r.l.l.l.r.l.r.l.ok := by
  apply Work.checked _ 0x1
  decide +kernel

theorem part_lrlrlrlllrlrrll : start.l.r.l.r.l.r.l.l.l.r.l.r.r.l.l.ok := by
  apply Work.checked _ 0x1b8cd98d2d9ab51b1e27368e344e99b51b1ae3172d94d728e9c5b3371c2366d0da71ad691e0d0
  decide +kernel

theorem part_lrlrlrlllrlrrlrlll : start.l.r.l.r.l.r.l.l.l.r.l.r.r.l.r.l.l.l.ok := by
  apply Work.checked _ 0x6ccd98
  decide +kernel

theorem part_lrlrlrlllrlrrlrllrl : start.l.r.l.r.l.r.l.l.l.r.l.r.r.l.r.l.l.r.l.ok := by
  apply Work.checked _ 0x6e8e366b51b60e5cd8f03366c6ad356c86d8d9b41b36359ad0d9cd81ac35a9ab9691ba1cccbb1c7318d9b873866cd9b0d9b0d9b61cd8398356c9ccb966b1074d6a36356b26b2e71b878e1a1b4d973206c6ce3670b9724dc719cf0dc343c761bc1cec3705ad3635a6c26e366cd839cd6c0d9c730d9b366c1cd9b341b38d9c03569acb99a46cce4b5c9366c6c6d8e19b363639b1b0d40e5c96d26b2d9986e363670b666cc4e6d86f06c739b0db60e6606b356a3596c9d8e398b6c71e386036668372716db0d8db1c31cb66ad91b835cda3c0b9b46b4e5a5cce486d8db41b6366ad50d9b6068359cb473d0b936d1b4d9b8e0789ced821ad64f1e1974d9b0e6c3b4760c0
  decide +kernel

theorem part_lrlrlrlllrlrrlrllrrl : start.l.r.l.r.l.r.l.l.l.r.l.r.r.l.r.l.l.r.r.l.ok := by
  apply Work.checked _ 0x72d37685c8e96b6472e46da8db486ce62d96d88db16b48da5ccbc711ad8b666e37040d65e33626cb5b1b1cd86a0
  decide +kernel

theorem part_lrlrlrlllrlrrlrllrrrl : start.l.r.l.r.l.r.l.l.l.r.l.r.r.l.r.l.l.r.r.r.l.ok := by
  apply Work.checked _ 0x72e6c635b6382db1ad86c6cd9b0dc1a365acd68e5d239c16cd8d59ab4356a6cad990db1b60d0
  decide +kernel

theorem part_lrlrlrlllrlrrlrllrrrrll : start.l.r.l.r.l.r.l.l.l.r.l.r.r.l.r.l.l.r.r.r.r.l.l.ok := by
  apply Work.checked _ 0x1d8ec370e761b8335b1c6b98e84e6cd86db06cce46e366c39b35b03671cc0ead1d6875b16e21d8ec19cce63a6399cc26ccd68d9b1b0d9c6c3669a9b36361cce3603665a9ad8ccd99b1b1a1aad536569b2b40dd86c6f0d85b4e369c26dc3c3968dcda1b873390768eb2d90ec7683b1d5b21e3b03399cc6b9873398d7304db46cd8d9b06e361cda6cd836706b4d9b1b360dc6e0d9b36366c1b38072e4b64ec71cc5b638f1c30de19bc385b4cda709b3636c366c6d83968d9b1b61b3636c1cb900f1b1a736360
  decide +kernel

theorem part_lrlrlrlllrlrrlrllrrrrlr : start.l.r.l.r.l.r.l.l.l.r.l.r.r.l.r.l.l.r.r.r.r.l.r.ok := by
  apply Work.checked _ 0x1cb2e719b8e13b25e3c3b643988ea7439d1b361b8db06c6b4d9b0d9b0e6d1b360e987333670e8d9b1b39c1b361b5c606b2d663956cac0d5cb92738b9e86c6e38474d6c86e3c39c339ad1b61b8f06c399b361b39c1cc6cd8d9b0da6c369b61b360f31d0365b26d8d8dc6c2db46c6d8d86c0365c8
  decide +kernel

theorem part_lrlrlrlllrlrrlrllrrrrl : start.l.r.l.r.l.r.l.l.l.r.l.r.r.l.r.l.l.r.r.r.r.l.ok :=
  Work.join start.l.r.l.r.l.r.l.l.l.r.l.r.r.l.r.l.l.r.r.r.r.l (by decide +kernel) part_lrlrlrlllrlrrlrllrrrrll part_lrlrlrlllrlrrlrllrrrrlr

theorem part_lrlrlrlllrlrrlrllrrrrr : start.l.r.l.r.l.r.l.l.l.r.l.r.r.l.r.l.l.r.r.r.r.r.ok := by
  apply Work.checked _ 0x6b4d5cb92374356a7334cf1c731a1b4d96c839ad91b1b4d96b2366b50363569ab646ce398b5c93c719bc3c3506cda35a6b2e66906b35a39725b26cb998366c6b356a06e38d90
  decide +kernel

theorem part_lrlrlrlllrlrrlrllrrrr : start.l.r.l.r.l.r.l.l.l.r.l.r.r.l.r.l.l.r.r.r.r.ok :=
  Work.join start.l.r.l.r.l.r.l.l.l.r.l.r.r.l.r.l.l.r.r.r.r (by decide +kernel) part_lrlrlrlllrlrrlrllrrrrl part_lrlrlrlllrlrrlrllrrrrr

theorem part_lrlrlrlllrlrrlrllrrr : start.l.r.l.r.l.r.l.l.l.r.l.r.r.l.r.l.l.r.r.r.ok :=
  Work.join start.l.r.l.r.l.r.l.l.l.r.l.r.r.l.r.l.l.r.r.r (by decide +kernel) part_lrlrlrlllrlrrlrllrrrl part_lrlrlrlllrlrrlrllrrrr

theorem part_lrlrlrlllrlrrlrllrr : start.l.r.l.r.l.r.l.l.l.r.l.r.r.l.r.l.l.r.r.ok :=
  Work.join start.l.r.l.r.l.r.l.l.l.r.l.r.r.l.r.l.l.r.r (by decide +kernel) part_lrlrlrlllrlrrlrllrrl part_lrlrlrlllrlrrlrllrrr

theorem part_lrlrlrlllrlrrlrllr : start.l.r.l.r.l.r.l.l.l.r.l.r.r.l.r.l.l.r.ok :=
  Work.join start.l.r.l.r.l.r.l.l.l.r.l.r.r.l.r.l.l.r (by decide +kernel) part_lrlrlrlllrlrrlrllrl part_lrlrlrlllrlrrlrllrr

theorem part_lrlrlrlllrlrrlrll : start.l.r.l.r.l.r.l.l.l.r.l.r.r.l.r.l.l.ok :=
  Work.join start.l.r.l.r.l.r.l.l.l.r.l.r.r.l.r.l.l (by decide +kernel) part_lrlrlrlllrlrrlrlll part_lrlrlrlllrlrrlrllr

theorem part_lrlrlrlllrlrrlrlr : start.l.r.l.r.l.r.l.l.l.r.l.r.r.l.r.l.r.ok := by
  apply Work.checked _ 0x1e4e2f475cb21cf41b74704dce8c6dd1c16d96ccd988daad99b10f47a0d96b99365ce23a799030d96cb89cb6c90e96e4e89b962e5d35cc8dd06dd47046b64e5e4e20d97a3d0d8c6cb4ec71b4e8674e8e9d6086d535ce286d4d673c2e439af1640d8
  decide +kernel

theorem part_lrlrlrlllrlrrlrl : start.l.r.l.r.l.r.l.l.l.r.l.r.r.l.r.l.ok :=
  Work.join start.l.r.l.r.l.r.l.l.l.r.l.r.r.l.r.l (by decide +kernel) part_lrlrlrlllrlrrlrll part_lrlrlrlllrlrrlrlr

theorem part_lrlrlrlllrlrrlrr : start.l.r.l.r.l.r.l.l.l.r.l.r.r.l.r.r.ok := by
  apply Work.checked _ 0x1ab964e65b8d8f223a6b6435a9ae646e839b51e1e2335a696e3636709b8e39b1e0d99b638335b1b361b6c1b366c36c1a86cb5936996ce367086b6366b0e6d41b2d99c939726c5b5b0d8db1b0c35a6cb972439ad8781cb0
  decide +kernel

theorem part_lrlrlrlllrlrrlr : start.l.r.l.r.l.r.l.l.l.r.l.r.r.l.r.ok :=
  Work.join start.l.r.l.r.l.r.l.l.l.r.l.r.r.l.r (by decide +kernel) part_lrlrlrlllrlrrlrl part_lrlrlrlllrlrrlrr

theorem part_lrlrlrlllrlrrl : start.l.r.l.r.l.r.l.l.l.r.l.r.r.l.ok :=
  Work.join start.l.r.l.r.l.r.l.l.l.r.l.r.r.l (by decide +kernel) part_lrlrlrlllrlrrll part_lrlrlrlllrlrrlr

theorem part_lrlrlrlllrlrrrl : start.l.r.l.r.l.r.l.l.l.r.l.r.r.r.l.ok := by
  apply Work.checked _ 0x1cccd2d9ac67892
  decide +kernel

theorem part_lrlrlrlllrlrrrrl : start.l.r.l.r.l.r.l.l.l.r.l.r.r.r.r.l.ok := by
  apply Work.checked _ 0x6ba67462d666b935a3996ce239d04dca5ab56cc948d74935b31ad51b48cd5a9ae51ae2d99b3847386ad98d5b2366c6c6b370d8356a6ad41b26cad4d9cd0e65ca6b90dc66e3866cb69c26ce35a3671ae40d66ad91acd5a839c6e1a1d2f1e192b671ad3a14d3b1d8699cce6349b364da6cc15e286b94b6c549b2d9b868d95ad28d6a46c8
  decide +kernel

theorem part_lrlrlrlllrlrrrrr : start.l.r.l.r.l.r.l.l.l.r.l.r.r.r.r.r.ok := by
  apply Work.checked _ 0x1e4f22e7869cec3613b25b63b4348d6a4da9ad1c8e65b8d8e27663c8bb1b5a873c1ae6d1e046ad64e5d21b4d5b239b03636c6d869cd9b0dc19cd39a34d9b361b360c6b4d686cda366d0e4cd9b1b4da1b268d6c86cad94d89cdb0d8e5e2339ad86e1b70d86366c6b4d5a86d8db0736370d9b46d81b1b3635a6ad90db1ad8366c6b35a1b8d9b039720d999733926b64b66e1b10d9ac6b39686cd6a06cb660
  decide +kernel

theorem part_lrlrlrlllrlrrrr : start.l.r.l.r.l.r.l.l.l.r.l.r.r.r.r.ok :=
  Work.join start.l.r.l.r.l.r.l.l.l.r.l.r.r.r.r (by decide +kernel) part_lrlrlrlllrlrrrrl part_lrlrlrlllrlrrrrr

theorem part_lrlrlrlllrlrrr : start.l.r.l.r.l.r.l.l.l.r.l.r.r.r.ok :=
  Work.join start.l.r.l.r.l.r.l.l.l.r.l.r.r.r (by decide +kernel) part_lrlrlrlllrlrrrl part_lrlrlrlllrlrrrr

theorem part_lrlrlrlllrlrr : start.l.r.l.r.l.r.l.l.l.r.l.r.r.ok :=
  Work.join start.l.r.l.r.l.r.l.l.l.r.l.r.r (by decide +kernel) part_lrlrlrlllrlrrl part_lrlrlrlllrlrrr

theorem part_lrlrlrlllrlr : start.l.r.l.r.l.r.l.l.l.r.l.r.ok :=
  Work.join start.l.r.l.r.l.r.l.l.l.r.l.r (by decide +kernel) part_lrlrlrlllrlrl part_lrlrlrlllrlrr

theorem part_lrlrlrlllrl : start.l.r.l.r.l.r.l.l.l.r.l.ok :=
  Work.join start.l.r.l.r.l.r.l.l.l.r.l (by decide +kernel) part_lrlrlrlllrll part_lrlrlrlllrlr

theorem part_lrlrlrlllrrl : start.l.r.l.r.l.r.l.l.l.r.r.l.ok := by
  apply Work.checked _ 0x1ae63a2b99b361b61936956d8e28da71ada64d686cd9c1e4972b94d6a366c6d16b66389adb1c4366c6ad4d8396ce1e4346ce636c32d9b1ae53686cd9c1e490dca9c6d8cad6ce1c64e55b4ca0b5a69ad3646b35685b3635a6c366c6b3609acd968dac2d9b1acd86cd9b0472ae54d56a8d9b361b6166cd9b0db0b1b638b36b1c583671b272b94d8d5a7039369c5d38c732d46ccd9b0d9b360cd66b46cd9b0635b346d619ad636c306b535a3a566b6636c31aae9c41d2365b272b94e3569c1ab4d99b216b4d63a55d38c6ab50d69b1ad35a0d06d8cb5b38744e56d28d69b38d91ad16b4d8d9a6b43666cd826b5a3a2d9c6b4d86b66104
  decide +kernel

theorem part_lrlrlrlllrrrl : start.l.r.l.r.l.r.l.l.l.r.r.r.l.ok := by
  apply Work.checked _ 0x6ab664d5cc8d725a6ccdb1c30d69ad0d3665ac732d46ccdb1c34d99ce1ac1ab5356a1a35a9ad1cab6c6d1356a1ad34d69b216b4d8da7174e31ccb50d9b1cad4d6834366c66d8e16c6cd8d366c6c361b3634b366c6986b3589d3392d36c6725a36731b61b3636c16c6cd8d6c366c6d833660d69b1b2b653681ae46cd8d366c6d83636669ad636c1b330d9b1b26c6cd364d983665ca4db1b61b6386c6d8da39c361b36366c366c6cd8363666cc6cd86cd98d9b06cc1ab4e66935b1966ccd8d8c0e717620d9b19b4c5b363366c709b2d932d69b347242
  decide +kernel

theorem part_lrlrlrlllrrrr : start.l.r.l.r.l.r.l.l.l.r.r.r.r.ok := by
  apply Work.checked _ 0x1acd8d5ac8e70f12d5a71b386b4b59361b2d913671b4d86b98696cb64d5a9c6b30d69b2d908d96cb9272d991b26cd8c6ae593996ce36708d9ad439b1866cb662d9724da3665b36326d0d94e5c972d26c6e363670b66c71b6384d9ac1ad3356a6c0d60d55b2e926cab5a642
  decide +kernel

theorem part_lrlrlrlllrrr : start.l.r.l.r.l.r.l.l.l.r.r.r.ok :=
  Work.join start.l.r.l.r.l.r.l.l.l.r.r.r (by decide +kernel) part_lrlrlrlllrrrl part_lrlrlrlllrrrr

theorem part_lrlrlrlllrr : start.l.r.l.r.l.r.l.l.l.r.r.ok :=
  Work.join start.l.r.l.r.l.r.l.l.l.r.r (by decide +kernel) part_lrlrlrlllrrl part_lrlrlrlllrrr

theorem part_lrlrlrlllr : start.l.r.l.r.l.r.l.l.l.r.ok :=
  Work.join start.l.r.l.r.l.r.l.l.l.r (by decide +kernel) part_lrlrlrlllrl part_lrlrlrlllrr

theorem part_lrlrlrlll : start.l.r.l.r.l.r.l.l.l.ok :=
  Work.join start.l.r.l.r.l.r.l.l.l (by decide +kernel) part_lrlrlrllll part_lrlrlrlllr

theorem part_lrlrlrllrlll : start.l.r.l.r.l.r.l.l.r.l.l.l.ok := by
  apply Work.checked _ 0x72e4e4f19f0c79e0c6cd8ec371d03d3a390f8ca70d995b2b946b6513666b1b35872b39c706cb66358da70d67386b3581acd8d59b41ab4d8d65ad236396d461b58e8f31c371b3367079b0366c6b61acda0d59b31b361ae4b535a5b06b8d9c06cd34d6c35a6cb60ae5b295b4a39ad347856ccb4d9968a1ab4d365688
  decide +kernel

theorem part_lrlrlrllrllr : start.l.r.l.r.l.r.l.l.r.l.l.r.ok := by
  apply Work.checked _ 0x763ac8f0e9d1d983d98366b1d86b4d5c9b07a0d971b35a3b0d69b35720f40f19ec31dc31b33b0dcd836c781b3635a39b3436719c76360d5b31ad1d3c1b8d9a6cd80d6669b6686b34d6d00e71e15b33999a8ae6d146ab5a6ad86d9a143ad1d684d9cc761acd6b0786cd8c6e2d1b3369a36730d96b346b4da35835a9b34366c6b46c397466e21acd5ac2b94d5a356b46b636856b4a72b941d588
  decide +kernel

theorem part_lrlrlrllrll : start.l.r.l.r.l.r.l.l.r.l.l.ok :=
  Work.join start.l.r.l.r.l.r.l.l.r.l.l (by decide +kernel) part_lrlrlrllrlll part_lrlrlrllrllr

theorem part_lrlrlrllrlrl : start.l.r.l.r.l.r.l.l.r.l.r.l.ok := by
  apply Work.checked _ 0x1cf43669b26ce6367303ceb40d5ccd8d91e90d69cd6984ecd8ec36c47d1e075a3d0e99d8c6d38d9c1ccec6359b36380f5a3ad01ed2e439716b8b91b8d9a6c780359ac69b35b0db06b4ba46cd8d9366c6cd8366c6736381acd8d9b0d935b2639c731b26b4d9a341aad949b363a36c4e58d6c6d86d8d86d8ce4366c6acd9b06b5c1acd66b435ae06b670e3651ccec74366cc367386cd98366cd987361b35b0d80f2d26cace66c6680
  decide +kernel
