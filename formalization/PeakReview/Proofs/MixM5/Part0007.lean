module

public import PeakReview.Proofs.MixM5.Part0006

/-! Mixed root 5, leaves 152044 through 173512 of the proposed subdivision.
The unsigned trace checks both children even if an earlier guard could have closed their parent. -/

@[expose] public section

namespace StatePeaks.Proof.Mesh.Fast.M5

set_option maxHeartbeats 40000000
set_option maxRecDepth 32768

theorem part_lrrrlllllrrrrlrllr : start.l.r.r.r.l.l.l.l.l.r.r.r.r.l.r.l.l.r.ok := by
  apply Work.checked _ 0x6ce9b42db1378c6bb1c1b36366c174da35b1b3608e746d8db05b3a6d09b3b18d74e8366c6cd82da6d1b36366c10da6d86b63616e369b609b36366c366c6c2d9b1b361b36366c11b638d939d1b636c0b66c6c6c9b36366c366c6c10e5a6cdb1b60b73a11d8b9366b635b05da6d087370bc4db1b61b36366c173a36c6b608d9d3685b626b6366c366c6cd82db1b61ad8d9b040
  decide +kernel

theorem part_lrrrlllllrrrrlrll : start.l.r.r.r.l.l.l.l.l.r.r.r.r.l.r.l.l.ok :=
  Work.join start.l.r.r.r.l.l.l.l.l.r.r.r.r.l.r.l.l (by decide +kernel) part_lrrrlllllrrrrlrlll part_lrrrlllllrrrrlrllr

theorem part_lrrrlllllrrrrlrlrl : start.l.r.r.r.l.l.l.l.l.r.r.r.r.l.r.l.r.l.ok := by
  apply Work.checked _ 0x1ad8d6c366c6cd82db1b61b36366c1366c6cd86cd8d9b05b36366c366c6cd82366c7638d86cd8d9b05ad8d6c366c6cd826cd8d9b0d9b1b360b66c6cd86cd8d9b04366c6cd86cd8d9b06cd8d9b0d9b1b3606cd8d9b0d9b1b360d9b1b361b36366c05b36366c366c6cd8366c6cd86cd8d9b0366c6cd61b35a35a6b41b36366c366c6cd6808dc6d8d6c16cda6d09ad8d9b0d9b1b360b69b61b36366c11b4db0d9b1b360b71b635b04d9b1b361b36366c16b6368d9b1b36086d36c366c6cd836d1b4d6c0d9b1b361b36366c1ad8d9b0d9b1b3602d6c6b61b36366c1b636c366c6cd81b36366c366c6cd8366c6cd86cd8d9b010
  decide +kernel

theorem part_lrrrlllllrrrrlrlrr : start.l.r.r.r.l.l.l.l.l.r.r.r.r.l.r.l.r.r.ok := by
  apply Work.checked _ 0x762d366d8db05ce9b4236e1789d368d6c6cd82d9b636c10d9d3685b626d8d6c366c6cd82da6d1ad8d9b0473a36c6d82d9ce84d9b1b361b36366c16d8d6c366c6cd820d69d8b91ad373a17621b366d8db06e740bb169ce8db1ad82d9b4db040
  decide +kernel

theorem part_lrrrlllllrrrrlrlr : start.l.r.r.r.l.l.l.l.l.r.r.r.r.l.r.l.r.ok :=
  Work.join start.l.r.r.r.l.l.l.l.l.r.r.r.r.l.r.l.r (by decide +kernel) part_lrrrlllllrrrrlrlrl part_lrrrlllllrrrrlrlrr

theorem part_lrrrlllllrrrrlrl : start.l.r.r.r.l.l.l.l.l.r.r.r.r.l.r.l.ok :=
  Work.join start.l.r.r.r.l.l.l.l.l.r.r.r.r.l.r.l (by decide +kernel) part_lrrrlllllrrrrlrll part_lrrrlllllrrrrlrlr

theorem part_lrrrlllllrrrrlrr : start.l.r.r.r.l.l.l.l.l.r.r.r.r.l.r.r.ok := by
  apply Work.checked _ 0x6b35a35a6b435a762e46b4e73685d88366b1b361acd68d69cb40ec5d2769b0bac474b4eb16873a35b1ad82d9b4db04d9b1ad86cd8d9b05b4d8d9b1b3608d9a6cd8d9b05ad6c6b609b4d8d9b1b360b666cd8d9b041ad35a359ac3b1789b35b1ad82ed8da11e9b0bb13ad8da1769a20359ad1acd61e2e4ed8da17a6c23cc5d2769b0bac41b3635b0d69d2d1ad35a06b4d68d66b0d6cd8d6c175b1b426ccd9b1b360b5b3635b0475b1b42ecd135b3635b05da6c20d9b1b361d62e93b4d17623a5a762d00
  decide +kernel

theorem part_lrrrlllllrrrrlr : start.l.r.r.r.l.l.l.l.l.r.r.r.r.l.r.ok :=
  Work.join start.l.r.r.r.l.l.l.l.l.r.r.r.r.l.r (by decide +kernel) part_lrrrlllllrrrrlrl part_lrrrlllllrrrrlrr

theorem part_lrrrlllllrrrrl : start.l.r.r.r.l.l.l.l.l.r.r.r.r.l.ok :=
  Work.join start.l.r.r.r.l.l.l.l.l.r.r.r.r.l (by decide +kernel) part_lrrrlllllrrrrll part_lrrrlllllrrrrlr

theorem part_lrrrlllllrrrrrl : start.l.r.r.r.l.l.l.l.l.r.r.r.r.r.l.ok := by
  apply Work.checked _ 0x1
  decide +kernel

theorem part_lrrrlllllrrrrrrll : start.l.r.r.r.l.l.l.l.l.r.r.r.r.r.r.l.l.ok := by
  apply Work.checked _ 0x73364d9b6360b9c6cd366c1cd9a1b26cd8e66cd8e6c0d9b1b04e66c96ccd8d92371c6c96cd8d924d9a6cd86cd366c1ad36686c9b36366c36366c6b61b36366c0d9b1b05b3636369366c6cd86d4da09b36364b66c6c91b363692d9d26d1ad6248
  decide +kernel

theorem part_lrrrlllllrrrrrrlrl : start.l.r.r.r.l.l.l.l.l.r.r.r.r.r.r.l.r.l.ok := by
  apply Work.checked _ 0x6cd366c363669b34364d9b1b361b1b36366c361b36366c0b66c6d1b49b36366c366b46d904d9a6cd86c6cd36686c96cd68d8d7248d9b1b1b26cda36914ec761b1b63b0d86cd8d9b073363c66c366c6cd816cd8d9b0d9b1b358366c6cd86cd8d9b026cd8d9b0d8d9b1b361b36366c0d9b1b0db1d86c73636c361b36366c0b66c6cd86b4e5a35ce886cd8d9b0d9ad1ace5a046cd8d9b0d9b1b0d9b1b361b36366c0d9b1b361b4da1b36366c366d02d9b1b1b49b36366c369b41b5368d69369cd986b64d9c810
  decide +kernel

theorem part_lrrrlllllrrrrrrlrr : start.l.r.r.r.l.l.l.l.l.r.r.r.r.r.r.l.r.r.ok := by
  apply Work.checked _ 0x74cd9366d8db02e761b34d9b0736686c9ccd8e66cd8d9b0366c6cd813a66c973b0d8e6cd0d9237386c6c96cd8d8d924dd3687616d8dd8f0366c6cd8369b61b36366c09b36c6d8374da0b673636c1ccd9b1cd81b36366c1b635d8f0366c6cd811d368d6c6b60d9b636c0b66c6cd86cd8d86cd8d9b0d9b1b3604db1b1b274da36c6c16cd8d8d9366c6cd86cd820
  decide +kernel

theorem part_lrrrlllllrrrrrrlr : start.l.r.r.r.l.l.l.l.l.r.r.r.r.r.r.l.r.ok :=
  Work.join start.l.r.r.r.l.l.l.l.l.r.r.r.r.r.r.l.r (by decide +kernel) part_lrrrlllllrrrrrrlrl part_lrrrlllllrrrrrrlrr

theorem part_lrrrlllllrrrrrrl : start.l.r.r.r.l.l.l.l.l.r.r.r.r.r.r.l.ok :=
  Work.join start.l.r.r.r.l.l.l.l.l.r.r.r.r.r.r.l (by decide +kernel) part_lrrrlllllrrrrrrll part_lrrrlllllrrrrrrlr

theorem part_lrrrlllllrrrrrrrl : start.l.r.r.r.l.l.l.l.l.r.r.r.r.r.r.r.l.ok := by
  apply Work.checked _ 0x1ad3535a6b43b25da688d68d725b3a760d8d924e5a762d1b35a35ac35a1b369b60b6e84dc9b1d8e3639c6c16cd9b1ccd8235c97a709ab992f4cd8d840d6e8975d31b09ad92ecd8da11ae91d3a3a760d8d92d69d86c6c6c92758ba4ed345d623a5a74b43a5d8e86d1b36366c16d34d9b1b3609d8e8d8d6c366c6cc2d69b1b36366c11ad93b36360b696c9acd9b1b040
  decide +kernel

theorem part_lrrrlllllrrrrrrrrll : start.l.r.r.r.l.l.l.l.l.r.r.r.r.r.r.r.r.l.l.ok := by
  apply Work.checked _ 0x1b35b63c1aec7602ed8da13666b63b0d8ec761b05ad9b1ad823cbb1d0da176689aec746c6b60bad3610d6d8ec1ccd9b1b606cd8d9b05b98dd8e0d9b1b3609b36366c36366c6b61b0d9b1b360b66c763b0d86cd8d9b047638d9b1d83b1d1d8ec0d9b1b360b5d8ec1ae91b36366c1366c761b1d8ec35b1d81b36366c1763b0d8e96c366c6cd820
  decide +kernel

theorem part_lrrrlllllrrrrrrrrlr : start.l.r.r.r.l.l.l.l.l.r.r.r.r.r.r.r.r.l.r.ok := by
  apply Work.checked _ 0x6cec760d758c366c6d86cd8d9b06e8d8d9b0d9b1b3602dc9b1d8e366c6cd836c761b3635b013b1d86b63b0758cec7606cd8d9b0d8d9b1b361b05d2ec74368d9b1b3635b0d823749a6b4d9b0d9a6cd83a6b416b35b1d86cd8ec1d8e8ec760274ba74363669b361b1ad30b669b363b0d8ec761b0439d1b1b361b36366c1ccd366c3669b3606cd8d85b63b0d9b1b360e6c761b36366c0d9b1b3609b36366c363669b361b34d9b0366b46d0b66c6cd86c6cd8d9b0d86cd6366b046b4e6c36c69b6360e9ad0d936c761b36366c1d8ec35b1d81b36366c36360b669b361b1ad36686c9b36366c36366c6b61b36366c0da6c10
  decide +kernel

theorem part_lrrrlllllrrrrrrrrl : start.l.r.r.r.l.l.l.l.l.r.r.r.r.r.r.r.r.l.ok :=
  Work.join start.l.r.r.r.l.l.l.l.l.r.r.r.r.r.r.r.r.l (by decide +kernel) part_lrrrlllllrrrrrrrrll part_lrrrlllllrrrrrrrrlr

theorem part_lrrrlllllrrrrrrrrr : start.l.r.r.r.l.l.l.l.l.r.r.r.r.r.r.r.r.r.ok := by
  apply Work.checked _ 0x1d8b939d1aec70d6d8ec05b369b98237317626ccd9ad36c1ba0b5aec70d763b010d9b636173a6d09adb1d835b4ec0da761b1b0b731bc61e3363b1c6c11ae4dd382d9b4ec1b61b26ec70d763b03b1d86c6c10d69d8bc472d3b4d85d88762e4dc6d8d6c16cda6d82373a17626d3730e66c78cd9b1cd80b71b635b040
  decide +kernel

theorem part_lrrrlllllrrrrrrrr : start.l.r.r.r.l.l.l.l.l.r.r.r.r.r.r.r.r.ok :=
  Work.join start.l.r.r.r.l.l.l.l.l.r.r.r.r.r.r.r.r (by decide +kernel) part_lrrrlllllrrrrrrrrl part_lrrrlllllrrrrrrrrr

theorem part_lrrrlllllrrrrrrr : start.l.r.r.r.l.l.l.l.l.r.r.r.r.r.r.r.ok :=
  Work.join start.l.r.r.r.l.l.l.l.l.r.r.r.r.r.r.r (by decide +kernel) part_lrrrlllllrrrrrrrl part_lrrrlllllrrrrrrrr

theorem part_lrrrlllllrrrrrr : start.l.r.r.r.l.l.l.l.l.r.r.r.r.r.r.ok :=
  Work.join start.l.r.r.r.l.l.l.l.l.r.r.r.r.r.r (by decide +kernel) part_lrrrlllllrrrrrrl part_lrrrlllllrrrrrrr

theorem part_lrrrlllllrrrrr : start.l.r.r.r.l.l.l.l.l.r.r.r.r.r.ok :=
  Work.join start.l.r.r.r.l.l.l.l.l.r.r.r.r.r (by decide +kernel) part_lrrrlllllrrrrrl part_lrrrlllllrrrrrr

theorem part_lrrrlllllrrrr : start.l.r.r.r.l.l.l.l.l.r.r.r.r.ok :=
  Work.join start.l.r.r.r.l.l.l.l.l.r.r.r.r (by decide +kernel) part_lrrrlllllrrrrl part_lrrrlllllrrrrr

theorem part_lrrrlllllrrr : start.l.r.r.r.l.l.l.l.l.r.r.r.ok :=
  Work.join start.l.r.r.r.l.l.l.l.l.r.r.r (by decide +kernel) part_lrrrlllllrrrl part_lrrrlllllrrrr

theorem part_lrrrlllllrr : start.l.r.r.r.l.l.l.l.l.r.r.ok :=
  Work.join start.l.r.r.r.l.l.l.l.l.r.r (by decide +kernel) part_lrrrlllllrrl part_lrrrlllllrrr

theorem part_lrrrlllllr : start.l.r.r.r.l.l.l.l.l.r.ok :=
  Work.join start.l.r.r.r.l.l.l.l.l.r (by decide +kernel) part_lrrrlllllrl part_lrrrlllllrr

theorem part_lrrrlllll : start.l.r.r.r.l.l.l.l.l.ok :=
  Work.join start.l.r.r.r.l.l.l.l.l (by decide +kernel) part_lrrrllllll part_lrrrlllllr

theorem part_lrrrllllrll : start.l.r.r.r.l.l.l.l.r.l.l.ok := by
  apply Work.checked _ 0x72ea4d68d69b436c786d8db0d9ad1b35a0e9b46d8d6c06ce7436c35ac6b586cd68d9ad06d36c35ac6b580763b0e9d0e71b0d9ad1b35a1ae91ad9ad0d683b1d8763b074e8e741b35a359cb43cc5e62366b46cd686b9016b66d3687370399ce36c6d83673a03656b46ce34d6cd61ad1ad35a023ac5d5a272d1cba4d686ce9d836e0d9ad1b35a1b35a359ad06d8d6b0d9ad1b35a0399cc739c1b35a36b60d69b435ad1ad61b35a359ad00ec71ce1d3b0e9d81ace5a35c8f172366b46cd6874bb10738e39c35c9b46b478b9033c66d368db1ad60dc6d3681b638db1b46b5a366b41ccdb1b601b8dc3670d9ad1b35a1ad1ad8d6c35a0e9d1d3b06cd86cd68d9ad0e97988d6b1b35a1ad010
  decide +kernel

theorem part_lrrrllllrlr : start.l.r.r.r.l.l.l.l.r.l.r.ok := by
  apply Work.checked _ 0x798bcc4eccd1766c688e9749cba435cdc36c1b35cda1d81b638da6d1ad8d6b06e369b6036e1e1b636c366b1b35a0e9b46d8d6c016e6378c35b39c36c1ccd9b4da1cdc023cc5e62766c6c2ecd8dc11d2e4ec5d88733b4d8760d74c3674e86dc1b35a366b0d66b46b35a0db1ad1b358d9ad01ccdb1b60d73835b1b46b4d68d66b41b3366b1ad802dd26d1d8e369b1ad8d6c1b369b603b1c6b5b1b43b3010
  decide +kernel

theorem part_lrrrllllrl : start.l.r.r.r.l.l.l.l.r.l.ok :=
  Work.join start.l.r.r.r.l.l.l.l.r.l (by decide +kernel) part_lrrrllllrll part_lrrrllllrlr

theorem part_lrrrllllrrl : start.l.r.r.r.l.l.l.l.r.r.l.ok := by
  apply Work.checked _ 0x1d99b30ba9353cb1766689ad0db1c6c9d3a366c1ad35a35a35c9359ad1ad35a1ae9c4d720733935a6b46b48738e4d6c9ad1ca26ce70e738369b35a1b535b21b4da369b40e746ce1b39c1b35a36746b435b89ad0d9ad1b35a1b535cc80e71ce1ce39c1af1c4d6ce88ec5d88da9ad91d2f3841d8e39c35b389ae4762e4068ea5d26a74e3670d69ad1ad1ad35a0d5ad28e56b4a48
  decide +kernel

theorem part_lrrrllllrrrl : start.l.r.r.r.l.l.l.l.r.r.r.l.ok := by
  apply Work.checked _ 0x6d69b60bc4f33453b385e9c2771b1b360bccd10da71b49b36369b41ad3635a4d69b46b64d6816b64d5b226d38da4d6c9ad1ad229ccd9b0d738366c6b4d686ccd69b40bb31d986b69a35b3604d9b46d368738da6d06b64d6c8d5b389ad0d6a6b46b64d73205b636369c35a6b46c6b4d6820
  decide +kernel

theorem part_lrrrllllrrrr : start.l.r.r.r.l.l.l.l.r.r.r.r.ok := by
  apply Work.checked _ 0x6b9c6d8e1b3a740b5ae4d9ce04f38d39c6c179c688ed8ec176c709ec746c6e360bd3a3639c6c10e9b46b58db06cda6d81b638da6b46cda0da71ad35a366b40d69cb46b4d720d9ac6cd9b1b606b35a35a6b4074ce4dc6d8db03671acd4d9ad06d6a1ad26cd9b1b60e66b58ec0d69ad1ad35a01b35a368da4db1ad61b358da0d69b2e46b646b5a49ad35a35a72d0d6d8e26b6761035ac6c6d26b67135a35b2417370db0db1ad86cd6366b41b4da36c6b603673a1b61adb1c35d8c359ad1acd6836c6d1ad635ad00da6d86b6366c1ce36c6d81acd68d66b435a6b46b4e5a0d9ac6cd686b35a359ad01b636c366b1b3583a746d8db035a6b46b4e5a1ad36968d6ce21b35a359ad0d69ad1ad35a008
  decide +kernel

theorem part_lrrrllllrrr : start.l.r.r.r.l.l.l.l.r.r.r.ok :=
  Work.join start.l.r.r.r.l.l.l.l.r.r.r (by decide +kernel) part_lrrrllllrrrl part_lrrrllllrrrr

theorem part_lrrrllllrr : start.l.r.r.r.l.l.l.l.r.r.ok :=
  Work.join start.l.r.r.r.l.l.l.l.r.r (by decide +kernel) part_lrrrllllrrl part_lrrrllllrrr

theorem part_lrrrllllr : start.l.r.r.r.l.l.l.l.r.ok :=
  Work.join start.l.r.r.r.l.l.l.l.r (by decide +kernel) part_lrrrllllrl part_lrrrllllrr

theorem part_lrrrllll : start.l.r.r.r.l.l.l.l.ok :=
  Work.join start.l.r.r.r.l.l.l.l (by decide +kernel) part_lrrrlllll part_lrrrllllr

theorem part_lrrrlllrlllll : start.l.r.r.r.l.l.l.r.l.l.l.l.l.ok := by
  apply Work.checked _ 0x6cd8d9b0d68d9b1b361b439b61c9b62366c6b35a1b358d69ad06cd8d9b0d6cd606cd635a72d0d6c5b3c708d96b361b4b5b1036c69d89b369b60e4d9b36846e369ad836b470d9b36c1c8da6d86cd8e66c1ad9a386cda35b1b360e902d6c6cd86c6cd878b91b36366c35a366c6cd86d0e6d872736c21cb4db16d88db1c9b626d369b60e4d9b368604
  decide +kernel

theorem part_lrrrlllrllllr : start.l.r.r.r.l.l.l.r.l.l.l.l.r.ok := by
  apply Work.checked _ 0x1b68da6b60d9ada0d6c6cd86cd8d9b06d35b0d6c6cd80d6c6b9b1b81b36366c1b4dcc35b1b3606cd8d9b0d9b1b358366c6cd86cd8d9b00d6c6cd86d1b4d6c361ccd1b36366c35acd68366c6cd86b4366c6b35a1ada46b4d680d98e6d1b86cda369ad836c6db01b68da6d8366b6835b1b361b36366c1b4d6c35b1b3601b368d8db1b0d68d6c6cd86d1b4d6c361ccd068
  decide +kernel

theorem part_lrrrlllrllll : start.l.r.r.r.l.l.l.r.l.l.l.l.ok :=
  Work.join start.l.r.r.r.l.l.l.r.l.l.l.l (by decide +kernel) part_lrrrlllrlllll part_lrrrlllrllllr

theorem part_lrrrlllrlllr : start.l.r.r.r.l.l.l.r.l.l.l.r.ok := by
  apply Work.checked _ 0x1b36c6e0e66d366d0e6d80db1e1b1b4d9b439b60db1ad86c6cd80da70d7386cdb1b81ccd8db1e1b07235b1b1b4d86b46d35b0d6c6cd8369b61b0d9b1b361b1b3606b4e5a35a762f105b36366d1b1b6361ad0d9ac6b4e5a08
  decide +kernel

theorem part_lrrrlllrlll : start.l.r.r.r.l.l.l.r.l.l.l.ok :=
  Work.join start.l.r.r.r.l.l.l.r.l.l.l (by decide +kernel) part_lrrrlllrllll part_lrrrlllrlllr

theorem part_lrrrlllrllrll : start.l.r.r.r.l.l.l.r.l.l.r.l.l.ok := by
  apply Work.checked _ 0x6cd8d9b0d9b1b360d9b1b361b36366c0d9b1b361b36366c1b36366c35a8366c6cd86b35a35a6b41b36366c366c6b3606cd8d9b0d9b1b360d9b1b361b36366c035b3586b691ad35a1b4d9b42da6cda11ad35a3969e2e435b16cdb1e08d9ac6b4d686d2d6c4366973349ccf1e0b6d1b8763b046cb5935b17339880b66c6cd86cd8d9b06b6366c361b36366c35a366d06cd8d9b0d9b1b360d9b1ad86cd8d9b0366c6cd86b66c1b34d9b0d681cb936c5b6235b26b691ad35a86cd9b0b66cd104
  decide +kernel

theorem part_lrrrlllrllrlr : start.l.r.r.r.l.l.l.r.l.l.r.l.r.ok := by
  apply Work.checked _ 0x1ce36c6d8367368366c6cd86cd8d9b06b635b0d9b1b360369b46d8db06cda6d06cd8e6c786c366c6cd6835b1b361b36366c035b1ad86cd8d9b06d8db0d9b1b3606cd8d9b0d68d9b1b361ad06cd8d9b0d9ac6cd6836c6b61b36366c0d66b1ad35a1ad35a35a6b41b36366b435ad35a00b6c761b4db0d6c6b60d9b46d36c06cdc36c36c6d1b36366c1b4d8db1ad806d368d6c6b60d9b0d9b1b361b46cd8369b46b635b0738da6d81b36366c35a366c6cd86b404
  decide +kernel

theorem part_lrrrlllrllrl : start.l.r.r.r.l.l.l.r.l.l.r.l.ok :=
  Work.join start.l.r.r.r.l.l.l.r.l.l.r.l (by decide +kernel) part_lrrrlllrllrll part_lrrrlllrllrlr

theorem part_lrrrlllrllrr : start.l.r.r.r.l.l.l.r.l.l.r.r.ok := by
  apply Work.checked _ 0x1ccd9b61cd839b61b86cda369ad836c6cda039b61b61b368d8db1b06b68da6b60db1b36835b1b361b36366c1b4d6c3602d9b8e1ce366d873606e38d9b1b360e6d87361b368d8db1b01366d1b4d6c1b6366d06d35b0d8d9ad1b06b6366c366c6cd8369ad86b6366c0d9b1b361b36366c1ad8d9b0db3601b36366c35a366c6cd86d1b361b8bc416d36c366c366c6cd8366d1b4d6c1ad8db41ad366c3636b46c0d9b1ad35a08
  decide +kernel

theorem part_lrrrlllrllr : start.l.r.r.r.l.l.l.r.l.l.r.ok :=
  Work.join start.l.r.r.r.l.l.l.r.l.l.r (by decide +kernel) part_lrrrlllrllrl part_lrrrlllrllrr

theorem part_lrrrlllrll : start.l.r.r.r.l.l.l.r.l.l.ok :=
  Work.join start.l.r.r.r.l.l.l.r.l.l (by decide +kernel) part_lrrrlllrlll part_lrrrlllrllr

theorem part_lrrrlllrlrlllll : start.l.r.r.r.l.l.l.r.l.r.l.l.l.l.l.ok := by
  apply Work.checked _ 0x1
  decide +kernel

theorem part_lrrrlllrlrllllrl : start.l.r.r.r.l.l.l.r.l.r.l.l.l.l.r.l.ok := by
  apply Work.checked _ 0x1b368d6c6cf1c0e936c6d8d6c1c8db1ae61b36366c1d49b4db0d9b1b360e435cc6cdb1e0763c369b1cd8369b6c1b3634db1b01ad366c3686d8d738399b1b68f0d836b470738db1b60db1b61b6369b0da6db00d9b1b3634db1b0d683666cd86d0d9e3878e39b1b606cd8d9b06d9a380
  decide +kernel

theorem part_lrrrlllrlrllllrr : start.l.r.r.r.l.l.l.r.l.r.l.l.l.l.r.r.ok := by
  apply Work.checked _ 0x1b358d69ad0da5ae62366c6cd686cb690d9b46b63678e0749ad8db1ae60d0e5a78b91cdb42dc4db1b35b05cd6d087336d86e0b9b686da1ada36c6cd836c6d35b0186b4d68e5a6e2f10d7317339b61b6086e3c369b368736c0b66d1ad8d9b05b6369ad826cd6366c6cd82d69ad8d9b0439b61b686b636369b05b368d6c6cd836c6d35b035b1b361b1b4d9b0d834366e385b68dc366cd68736c0c78e39b1b60b9ada1cdb06b68d8db1b040
  decide +kernel

theorem part_lrrrlllrlrllllr : start.l.r.r.r.l.l.l.r.l.r.l.l.l.l.r.ok :=
  Work.join start.l.r.r.r.l.l.l.r.l.r.l.l.l.l.r (by decide +kernel) part_lrrrlllrlrllllrl part_lrrrlllrlrllllrr

theorem part_lrrrlllrlrllll : start.l.r.r.r.l.l.l.r.l.r.l.l.l.l.ok :=
  Work.join start.l.r.r.r.l.l.l.r.l.r.l.l.l.l (by decide +kernel) part_lrrrlllrlrlllll part_lrrrlllrlrllllr

theorem part_lrrrlllrlrlllrl : start.l.r.r.r.l.l.l.r.l.r.l.l.l.r.l.ok := by
  apply Work.checked _ 0x1
  decide +kernel

theorem part_lrrrlllrlrlllrrl : start.l.r.r.r.l.l.l.r.l.r.l.l.l.r.r.l.ok := by
  apply Work.checked _ 0x6d8d8db135a4da6b61b3639c6c1d2367386d86c9ad26ce6399b63c0d9b1b360ea435b1b873689b3636346cdb0d9a6d360da6cd343693666c60
  decide +kernel

theorem part_lrrrlllrlrlllrrr : start.l.r.r.r.l.l.l.r.l.r.l.l.l.r.r.r.ok := by
  apply Work.checked _ 0x1ad3972365e27362db610d9b3c1738da7368235a6b46b4f1721ad8b99b68f0436c5e2736c2db446d366c2d9b3684d9b46cd85b6369ad821b4f0d9b1cd82d69cd6c1b34d35b1b046ce70b71c735b0db41399b63c16db0db0db1b1b4d820d9b6866b4d936c6d3609ad364d35b1b1b246d2d69b249e38b9ada1b684db46d8d9b05b6366b609b4d6c366c6c2d6d1ad8d9b0436c786d8d9b0e6cd819b35369b360cdb1b1b26cd6c366c106cd364db46d360cd6c6c6c9b4d9b0d9b04d6c6c6c9a6cd8d92366c6c9b3634539ada1cdb05ada366c36c6cd826d366c366c6c366d86b6366c0d4d9b1b361b361ad3668d9b046d8d9b0da6cd8366c6c6cd8d83366c6c9b36366c1b3634d9b1b0680
  decide +kernel

theorem part_lrrrlllrlrlllrr : start.l.r.r.r.l.l.l.r.l.r.l.l.l.r.r.ok :=
  Work.join start.l.r.r.r.l.l.l.r.l.r.l.l.l.r.r (by decide +kernel) part_lrrrlllrlrlllrrl part_lrrrlllrlrlllrrr

theorem part_lrrrlllrlrlllr : start.l.r.r.r.l.l.l.r.l.r.l.l.l.r.ok :=
  Work.join start.l.r.r.r.l.l.l.r.l.r.l.l.l.r (by decide +kernel) part_lrrrlllrlrlllrl part_lrrrlllrlrlllrr

theorem part_lrrrlllrlrlll : start.l.r.r.r.l.l.l.r.l.r.l.l.l.ok :=
  Work.join start.l.r.r.r.l.l.l.r.l.r.l.l.l (by decide +kernel) part_lrrrlllrlrllll part_lrrrlllrlrlllr

theorem part_lrrrlllrlrllrl : start.l.r.r.r.l.l.l.r.l.r.l.l.r.l.ok := by
  apply Work.checked _ 0x1b36366c366c6cd60d9b1b361b36366c0d9b1acd686cd635a6b41b36366c35b3580d9ad1ad35a1ad35a35a72d06cd8d9ad0d9ac6b4d681ad35a3969b8b90d69cb478b939b616e20d66b46b4d686b4d68d69cb4035ad35a1ad91ad35a1cd9b60e4db6186b4d68e5a72e436c5b39c235a6b46b4d686cb6c4369b61b3c70d9b4db406b366c386da36c6cf1c0dac6034
  decide +kernel

theorem part_lrrrlllrlrllrr : start.l.r.r.r.l.l.l.r.l.r.l.l.r.r.ok := by
  apply Work.checked _ 0x6cd68d69ad0d69ad1ad90d9b1b35a1b358d69ad035a6b46b4e5c86b4d68d973886b35a35a6b435a6b46b4d680d9a6cda1ad1ae46b49ad35a369ad1b4d6878b90d69ad1b2d9e106cb9365b688e66d3648d6c935a72e46db0b713a6cdb05cdb421b2dc784d9e16cd4e6cd82035a9ad1aa6b4d6a356d88738d9369371b6366e0721ab64d6c8d94d9b36c16cd9a89b628364
  decide +kernel

theorem part_lrrrlllrlrllr : start.l.r.r.r.l.l.l.r.l.r.l.l.r.ok :=
  Work.join start.l.r.r.r.l.l.l.r.l.r.l.l.r (by decide +kernel) part_lrrrlllrlrllrl part_lrrrlllrlrllrr

theorem part_lrrrlllrlrll : start.l.r.r.r.l.l.l.r.l.r.l.l.ok :=
  Work.join start.l.r.r.r.l.l.l.r.l.r.l.l (by decide +kernel) part_lrrrlllrlrlll part_lrrrlllrlrllr

theorem part_lrrrlllrlrlrl : start.l.r.r.r.l.l.l.r.l.r.l.r.l.ok := by
  apply Work.checked _ 0x1b36366c35a366c6cd86d0d6a6ad91b4d6a0d9b1acd686cd635a6b41b36366c35b21b3635a6b436c5b39c2365b361b4b5b1036d85d89b369b60b66cda11b636c6d83a4d9b4db068da6d86cd8d9b0749b368d6c6cd8340b66c6cd86c6d9b0d878b91b36366c35a366c6cd86d0e6d866da21cb936d16d88db619b626d369b60d366cda104
  decide +kernel

theorem part_lrrrlllrlrlrr : start.l.r.r.r.l.l.l.r.l.r.l.r.r.ok := by
  apply Work.checked _ 0x6d35b0d6c6cd836d1b4d6c0d9b1b361b36366c1ad8d9b0d9b1b360366c6e38d9b1cd81b36366c1ad8d9b0d9b1b3606cd8d9b0d9b1acd68366c6cd86cd8d9b00d9b1b361ad1b36366c36872e46cd8d66b0d68d9b1b361ad0db4726d8c0d98d9ada1cda1b4d6c35b1b360d9b46d6c06d35b0d6c6cd836d1b4d6c0d9b1b361b36366c1ad8d9b0d9b1b3601b635b0d8db61b0d68d9b1b361ad1ad8d9b0d872d068
  decide +kernel

theorem part_lrrrlllrlrlr : start.l.r.r.r.l.l.l.r.l.r.l.r.ok :=
  Work.join start.l.r.r.r.l.l.l.r.l.r.l.r (by decide +kernel) part_lrrrlllrlrlrl part_lrrrlllrlrlrr

theorem part_lrrrlllrlrl : start.l.r.r.r.l.l.l.r.l.r.l.ok :=
  Work.join start.l.r.r.r.l.l.l.r.l.r.l (by decide +kernel) part_lrrrlllrlrll part_lrrrlllrlrlr

theorem part_lrrrlllrlrrllll : start.l.r.r.r.l.l.l.r.l.r.r.l.l.l.l.ok := by
  apply Work.checked _ 0x1
  decide +kernel

theorem part_lrrrlllrlrrlllrl : start.l.r.r.r.l.l.l.r.l.r.r.l.l.l.r.l.ok := by
  apply Work.checked _ 0x6b62e67368dc13673178e39b1b608da5ae626d8b6738435b1b3c707336c7839b46e1b63639b016d35b0d9b1e38d8239b686da1b368da6cd836c6cd6c05ad8d9b0d9b1b360b69ad86b6366c1366c6cd86cd8d9b05ad8d9b0d9b1b36086d8d9b60e6d8369ad86d9b06b68d82d6c6cd86cd8d9b06d35b0d6c6cd81b36366c36cd8366c6cd86c11cce6d86e0b69ada1cdb06cd8d6c6cd8369b4d6c04dc71cd8e6c16d8d9ad839b68369ad86c6cda36087368dc36b4760d6b46d6875a3b0366b61b66c1ada361b668d8d9b06cd8d9b0d9b1b360d69b346cd8d9b03669b346c6b353603698f1c74e1d8ec3986d8d8e6c36366b1b66c1ad361b4d8d9b010
  decide +kernel

theorem part_lrrrlllrlrrlllrr : start.l.r.r.r.l.l.l.r.l.r.r.l.l.l.r.r.ok := by
  apply Work.checked _ 0x1ad35a35a72e435a6b472d371720d9b1ad35a1acd635a6b40d69b1cb4d86ce70b6c78763846cd8d66c35a5b34839b616e26d68bb11ad66d0bad136b45d88736d0b9b44da6cd685b35b08da6cd1b36366c16cd8da6cd826b4d9b1b360b5a6b4d9a1072d35a3a5a72d0e5a6e2f11b4d6d0b9b6139ad16d6881cb9358ec5c9ac366b45b5a2758bb11b359ac2d9ad13ad17620d66c6b4d8738d8bb176272d00
  decide +kernel

theorem part_lrrrlllrlrrlllr : start.l.r.r.r.l.l.l.r.l.r.r.l.l.l.r.ok :=
  Work.join start.l.r.r.r.l.l.l.r.l.r.r.l.l.l.r (by decide +kernel) part_lrrrlllrlrrlllrl part_lrrrlllrlrrlllrr

theorem part_lrrrlllrlrrlll : start.l.r.r.r.l.l.l.r.l.r.r.l.l.l.ok :=
  Work.join start.l.r.r.r.l.l.l.r.l.r.r.l.l.l (by decide +kernel) part_lrrrlllrlrrllll part_lrrrlllrlrrlllr

theorem part_lrrrlllrlrrllrl : start.l.r.r.r.l.l.l.r.l.r.r.l.l.r.l.ok := by
  apply Work.checked _ 0x1
  decide +kernel

theorem part_lrrrlllrlrrllrrlll : start.l.r.r.r.l.l.l.r.l.r.r.l.l.r.r.l.l.l.ok := by
  apply Work.checked _ 0x1b36366c366c6cd8366c6cd86cd8d9b0366c6cd86cd8d9b06cd8d9b0db3602d9b1b361b3616cd8d9b0d9b1b3609b36366c366c2d9b1b361b36366c10d9b1b1ad86cd8d9b0da1b363635a36cd86d416cd8d9366c6b68366c6a6cd8d5a08d9b1b361b36366c1ad3668d9b1b3606cd36636cd83569b05b36366c366c6cd8366c6cd86cd8d9b03669b346cd8d9b06b358db36026cd8d9b0d8d9b1b361b0db361b1b360b66c6cd86b66c1b36366c35a1b36366c35a36cd86c10
  decide +kernel
