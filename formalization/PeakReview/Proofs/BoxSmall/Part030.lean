module

public import PeakReview.Proofs.BoxSmall.Part029

/-! Appendix B, small tree. Each hexadecimal instruction word describes one subtree
in preorder, low bit first. Its leaves are checked by reduction. This file covers
7693 leaves, numbered 231711 through 239403 from left to right. -/

@[expose] public section

namespace StatePeaks.Proof.FastBox.Direct.SmallProof

set_option maxHeartbeats 12000000
set_option maxRecDepth 16384

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrllrlllrlrl : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.l.r.l.l.l.r.l.r.l.ok := by
  apply Task.checked _ 0x6b5635678c36366d1c369b1b1b8e0d5a9b34d91e33c46dd21ad366c36d81b39634db0e69b6035b1b4cda61ad8d7306b4d5ad30e9ad6035a6b472e4e5c873393972359b31acd980d9c71b8e1b363c3b1c1d8e3b13ce1d1d21ab535a6b43969cb46ccd98d99b00
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrllrlllrlrrl : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.l.r.l.l.l.r.l.r.r.l.ok := by
  apply Task.checked _ 0x735b0e3670db1c6ce0d6c72ce586db06d8dc1b368dd0d6c0d6c6b4735b06b61b339b0ec1cb36358d59ab1ab365835b360d5b4d68760356a6b4d6872e4e5a3666cc6ccd980
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrllrlllrlrrr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.l.r.l.l.l.r.l.r.r.r.ok := by
  apply Task.checked _ 0x1b35a6b435c9ae46b366359b303636c72d353666c6cd81b0d9ad35a1ad35a366b1b3606c6d8d59b2c360d69ad1cce6399cc1acd98d66cc3b361d681b74e81ad353969cb43666c6cce1b3635c3671c0db56a06b4d68e6731b34366b1cd875a3c0dba740d59ab1b2e4e71c86dab500eb1d8763c19cc6b36364d671b383c6788db1d33a74078b3398e59cb1a6d8d81ad35a71d3874ec39c1a6b4d68d726b43a5d8835a72cd3356a6b4c6c035a6b472e4e5c86ccd98d99cc359b31acd980
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrllrlllrlrr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.l.r.l.l.l.r.l.r.r.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.l.r.l.l.l.r.l.r.r pass_llrlllllrrrlrllrlllrrrlrlrllrlrllrlllrlrrl pass_llrlllllrrrlrllrlllrrrlrlrllrlrllrlllrlrrr

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrllrlllrlr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.l.r.l.l.l.r.l.r.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.l.r.l.l.l.r.l.r pass_llrlllllrrrlrllrlllrrrlrlrllrlrllrlllrlrl pass_llrlllllrrrlrllrlllrrrlrlrllrlrllrlllrlrr

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrllrlllrl : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.l.r.l.l.l.r.l.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.l.r.l.l.l.r.l pass_llrlllllrrrlrllrlllrrrlrlrllrlrllrlllrll pass_llrlllllrrrlrllrlllrrrlrlrllrlrllrlllrlr

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrllrlllrrl : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.l.r.l.l.l.r.r.l.ok := by
  apply Task.checked _ 0x6b4d68e5a72e436ad4d69ad071b66b4d4386d5a9ad35a0e36cd58706d8e67273391b3398d99cc0dc39cb4e5a399cc7336070db1cce4e5a366731cce60787356a6cd364380dab35a6b40da9ab51b6c38d98db19cc39b3561c6d8e1b68e36701b6ad40d69ad1cb939686d59ad350e36d1c36b61c6ce0db1ad35366c6ce078735b0e1b4d59b2c3c36c701b66b4d681ab5356a3666c73386ce370d9c7036d5a80
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrllrlllrrr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.l.r.l.l.l.r.r.r.ok := by
  apply Task.checked _ 0x6d8e67273391b8cf18dc6730370e72d3968e6731cce6070db1cce4e5c8dc6731e33981e1ce5a6a7334d90e0
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrllrlllrr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.l.r.l.l.l.r.r.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.l.r.l.l.l.r.r pass_llrlllllrrrlrllrlllrrrlrlrllrlrllrlllrrl pass_llrlllllrrrlrllrlllrrrlrlrllrlrllrlllrrr

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrllrlllr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.l.r.l.l.l.r.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.l.r.l.l.l.r pass_llrlllllrrrlrllrlllrrrlrlrllrlrllrlllrl pass_llrlllllrrrlrllrlllrrrlrlrllrlrllrlllrr

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrllrlll : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.l.r.l.l.l.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.l.r.l.l.l pass_llrlllllrrrlrllrlllrrrlrlrllrlrllrllll pass_llrlllllrrrlrllrlllrrrlrlrllrlrllrlllr

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrllrllrl : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.l.r.l.l.r.l.ok := by
  apply Task.checked _ 0x1ad35a399cc733983b31d98799b0f3380
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrllrllrrl : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.l.r.l.l.r.r.l.ok := by
  apply Task.checked _ 0x1ee9d0cd8774e866c1e9d1d3a19b0f4e8e9d0cd819d3a3c9d0c3dd3a19b0eccd83d2e93361d66c0ce9d1d3a183d68eb43ad1d6833ac761d63ac187ad1d6875a3ad06763b0eb1d60c0
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrllrllrrr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.l.r.l.l.r.r.r.ok := by
  apply Task.checked _ 0x6cd69ad0ec76136366b4d6873398e6730d99b6386ccdc701b6c0d9ad35a1d8ec26c6cd69ad0e6731cce61b33718d99b8c0db603a74763b066c72d3968e6731cce60d673a7474e8386b374e8e9d0706b4dd3a1d3a3b1d81b0d69ba743a74763b036036b4d68d69ad01d3a3b1d83363969cb473398e67306b374e8e9d070d66e9748e0d66e98e9d1d8ec0d86b36c6c6c06d69ad1ad35a00
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrllrllrr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.l.r.l.l.r.r.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.l.r.l.l.r.r pass_llrlllllrrrlrllrlllrrrlrlrllrlrllrllrrl pass_llrlllllrrrlrllrlllrrrlrlrllrlrllrllrrr

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrllrllr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.l.r.l.l.r.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.l.r.l.l.r pass_llrlllllrrrlrllrlllrrrlrlrllrlrllrllrl pass_llrlllllrrrlrllrlllrrrlrlrllrlrllrllrr

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrllrll : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.l.r.l.l.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.l.r.l.l pass_llrlllllrrrlrllrlllrrrlrlrllrlrllrlll pass_llrlllllrrrlrllrlllrrrlrlrllrlrllrllr

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrllrlrll : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.l.r.l.r.l.l.ok := by
  apply Task.checked _ 0x6b4d68e5c9cb90dc66e31b8cdc61b563a7474e83639b35a6b41c36c74e8e9d06c7366b4d68380
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrllrlrlrlllll : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.l.r.l.r.l.r.l.l.l.l.l.ok := by
  apply Task.checked _ 0x1cce4e67236d866e31ba3371839b35a6b41c6db0e1cd9ad35a0e36d861ab535a6b435a6b46b6635cc0d8d6b4d46b4d68e5c9cb41b0d9ad35a1ad35a35cc6b41b1b56a356a72d350d80
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrllrlrlrllllrll : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.l.r.l.r.l.r.l.l.l.l.r.l.l.ok := by
  apply Task.checked _ 0x1b3365c9b38e46b0ed360ecd8c743574e393a71c8c75a6876698e83a74668db1b3a471cda386d8d8e39c706b4d4d69ad0e9788d8d9b1b3961b0d59ab1a6c6cd8d81ad35a66c35a73360d69accd986b4d6c03a59b1ac6ce3636670e71b1ae1b3638366c71d8e1ae70ec3b1c03b316752c69b338d9c3671ae0d699b1b361b3635b035a6b61d3b074ec39d01b3365c9d8e391cb3a580
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrllrlrlrllllrlr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.l.r.l.r.l.r.l.l.l.l.r.l.r.ok := by
  apply Task.checked _ 0x6b4d8db1ad835b0d6cd8760d699ab356366c1d9b06b69b0ec0d6c761d274e8e90d99c9b3391b8cdc63719b306ccd98d99b30d9b1b3361b36366c03b1674b1ad1cb4d4d99b1b360d99b1b26ce38d9c03b1c749e62e91d2cd1b334e668d99b31b3360d66c6b386b4d6c35a701accd59b2c72ce580
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrllrlrlrllllrl : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.l.r.l.r.l.r.l.l.l.l.r.l.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.l.r.l.r.l.r.l.l.l.l.r.l pass_llrlllllrrrlrllrlllrrrlrlrllrlrllrlrlrllllrll pass_llrlllllrrrlrllrlllrrrlrlrllrlrllrlrlrllllrlr

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrllrlrlrllllrrl : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.l.r.l.r.l.r.l.l.l.l.r.r.l.ok := by
  apply Task.checked _ 0x6d6c38dc70db1c6ce0db1b2ce5c86e1b63c1b35a370d9c0e59cb1b346cd5a8d5a9b363641b3369b41ad34d6c6cd83b81cb39635a3969a9ccd8d9b06cce364d9b1c6b6380d5ad8d9b03666acd9639672e41d9b00d5a9ad35a1b33663666cc36d5a871b6c31b6ad438dc6039c71c9ae38f1c1d8e3a4ec5d21b35a6b43969cb46e33663666c03671b86e386cdc370d6c706b66c3b0ec4ed35a1d1e621ab535a6b4366731b3361b68e366371c6cc072ce58d68d6ac6ad4d9c6c80
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrllrlrlrllllrrr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.l.r.l.r.l.r.l.l.l.l.r.r.r.ok := by
  apply Task.checked _ 0x7339399a36d19cc6e339835a6b61b86cd87363635b06ce58d9cb0e6cd58399b60da6c73686b6039ad35a397272d0356a6ce3646e38e4ec71c87356a6b4d680e669b26ccd8d9c1b3638ec70d6e1d876381cd69ad1cb4e5a06b63966c36cd580
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrllrlrlrllllrr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.l.r.l.r.l.r.l.l.l.l.r.r.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.l.r.l.r.l.r.l.l.l.l.r.r pass_llrlllllrrrlrllrlllrrrlrlrllrlrllrlrlrllllrrl pass_llrlllllrrrlrllrlllrrrlrlrllrlrllrlrlrllllrrr

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrllrlrlrllllr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.l.r.l.r.l.r.l.l.l.l.r.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.l.r.l.r.l.r.l.l.l.l.r pass_llrlllllrrrlrllrlllrrrlrlrllrlrllrlrlrllllrl pass_llrlllllrrrlrllrlllrrrlrlrllrlrllrlrlrllllrr

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrllrlrlrllll : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.l.r.l.r.l.r.l.l.l.l.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.l.r.l.r.l.r.l.l.l.l pass_llrlllllrrrlrllrlllrrrlrlrllrlrllrlrlrlllll pass_llrlllllrrrlrllrlllrrrlrlrllrlrllrlrlrllllr

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrllrlrlrlllrl : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.l.r.l.r.l.r.l.l.l.r.l.ok := by
  apply Task.checked _ 0x1b3366366730d9c6dab0e1b38db61c0d6734d86b399c1e9d1d3a19b0f4e8e9d0cd80
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrllrlrlrlllrrl : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.l.r.l.r.l.r.l.l.l.r.r.l.ok := by
  apply Task.checked _ 0x1ad35a738ce718cd9ad3a1b06b4d666d306b4f1666b4e8ec760c35a6b5981e8f426b366359b30d66cc6b3660eb1d610d69ad35b30e9d83a6b61d3a0d359b31acd986b366359b30758ec20f5d8f0f1e0c3ad983af151e833ccd8799b07a74568ead061f47a1e899d9b0ece0eb475a0c0
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrllrlrlrlllrrrll : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.l.r.l.r.l.r.l.l.l.r.r.r.l.l.ok := by
  apply Task.checked _ 0x1acd9d29b0d6734d83d3a3a743361e97499b03ad1d684d69ad1e4e8758eb08e9ad35366c6c871cd68e1cd9cb0e371c1ab535a6a366c738738e7036e9d0369b3961b6c0d6c6cd86db073636d01ce3c3c4ce9d1d3a18d9a69ab356366c0d5b31ab69b03574e8ec4c6b4cd96a6ce36478cf106b6635b363406b4d68e5a72d0d99b31b33661b339ba470d99cd8e00
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrllrlrlrlllrrrlrll : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.l.r.l.r.l.r.l.l.l.r.r.r.l.r.l.l.ok := by
  apply Task.checked _ 0x1ad35a397272e43666e31b33661b38e6e9d070d9c7374e8380
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrllrlrlrlllrrrlrlrl : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.l.r.l.r.l.r.l.l.l.r.r.r.l.r.l.r.l.ok := by
  apply Task.checked _ 0x7670eb83ad875b033a7474e863671b86ce386cd8d70d6c781d3b0e9c3a761d21ad3535a6b435c9ad1acd98d66cc0366b1cd875a3c19d3a3a7431e38e4f1c7239668d5a9ad35a1ad35366c6ce00eb475a1d68f419d8ec3b1d831b3363b0d6c7835b1db06b63b03a7467a2399c9cce46ccf18d99cc1acd98d66cc359b361b35a01e8f0f44ce9d1d8ec18ec71c9d2e91a7334e668d99cc6b360d9ac738735a3c00
  decide +kernel
