module

public import PeakReview.Proofs.BoxExtended.Part033

/-! Appendix B, extended tree. Each hexadecimal instruction word describes one subtree
in preorder, low bit first. Its leaves are checked by reduction. This file covers
7831 leaves, numbered 262966 through 270796 from left to right. -/

@[expose] public section

namespace StatePeaks.Proof.FastBox.Direct.ExtendedProof

set_option maxHeartbeats 12000000
set_option maxRecDepth 16384

theorem pass_llrlllllrrrlrrr : extended.l.l.r.l.l.l.l.l.r.r.r.l.r.r.r.ok := by
  apply Task.checked _ 0x7e1f039e46dc36e0ee1d8366cd86db506d6e436e03a7ad1c1e4f381d8dad35a35a6b903cb9c3978e06d5ad1ab5a003cbc70f381b3b1e1b8770f0f1e074ec39c3ce1e6c1d8ec00d9c7a3d0f1e06cb99365ce30d9ac6dab506cdcb90db606cd8db60e746e06e36371ad35a39726b9036738e70f1e1cf01cd69ad1cb4e5a0366c6d8d69b46b93681b3c67c3c0e6acd69ad001ce3c71ce1f0f83b1e039b1ba370e78366e1ce0db93721b66ad41d8ec1b59e2e7036b56b40ed877000
  decide +kernel

theorem pass_llrlllllrrrlrr : extended.l.l.r.l.l.l.l.l.r.r.r.l.r.r.ok :=
  Task.join extended.l.l.r.l.l.l.l.l.r.r.r.l.r.r pass_llrlllllrrrlrrl pass_llrlllllrrrlrrr

theorem pass_llrlllllrrrlr : extended.l.l.r.l.l.l.l.l.r.r.r.l.r.ok :=
  Task.join extended.l.l.r.l.l.l.l.l.r.r.r.l.r pass_llrlllllrrrlrl pass_llrlllllrrrlrr

theorem pass_llrlllllrrrl : extended.l.l.r.l.l.l.l.l.r.r.r.l.ok :=
  Task.join extended.l.l.r.l.l.l.l.l.r.r.r.l pass_llrlllllrrrll pass_llrlllllrrrlr

theorem pass_llrlllllrrrrl : extended.l.l.r.l.l.l.l.l.r.r.r.r.l.ok := by
  apply Task.checked _ 0x7338dc74d723cc6ce6070dd3a19b1b56b4397272e46ce6366cc0f03d15a75a33cc7661d8ec0db074e8ad35a73391b36399cc1d98ece0eb1f45681cf474e803d63b383d6833a747a187b3361d67075a3ad0674e8e9d0c1d68eb40
  decide +kernel

theorem pass_llrlllllrrrrr : extended.l.l.r.l.l.l.l.l.r.r.r.r.r.ok := by
  apply Task.checked _ 0x7e1f0639b66c3ce0ecd874da6d81e70e9cde8803e3c3c7831b336731b8e61b8dc371ce07639a6dd3a03b1b36b9c03a6b3674e8874d6ce710039bf0ee0f807c78539ce371b83ce0ed61d738ec7830763f1e1400fad1d6c1f418775d8f30f60c3ec7878f060f47a0c1e8f40
  decide +kernel

theorem pass_llrlllllrrrr : extended.l.l.r.l.l.l.l.l.r.r.r.r.ok :=
  Task.join extended.l.l.r.l.l.l.l.l.r.r.r.r pass_llrlllllrrrrl pass_llrlllllrrrrr

theorem pass_llrlllllrrr : extended.l.l.r.l.l.l.l.l.r.r.r.ok :=
  Task.join extended.l.l.r.l.l.l.l.l.r.r.r pass_llrlllllrrrl pass_llrlllllrrrr

theorem pass_llrlllllrr : extended.l.l.r.l.l.l.l.l.r.r.ok :=
  Task.join extended.l.l.r.l.l.l.l.l.r.r pass_llrlllllrrl pass_llrlllllrrr

theorem pass_llrlllllr : extended.l.l.r.l.l.l.l.l.r.ok :=
  Task.join extended.l.l.r.l.l.l.l.l.r pass_llrlllllrl pass_llrlllllrr

theorem pass_llrlllll : extended.l.l.r.l.l.l.l.l.ok :=
  Task.join extended.l.l.r.l.l.l.l.l pass_llrllllll pass_llrlllllr

theorem pass_llrllllr : extended.l.l.r.l.l.l.l.r.ok := by
  apply Task.checked _ 0x6d98fc2738f1b83ce0f1b6878ed00d678f1e0d1e70bb61cdb078f036b1cd6c1b366366e36078f436b1b97301d366b0da6ce60e6d87366cc00e7a1b4de70bc40d9e2ce7619dd0ef8f0821b3c785a768ec3c3be38879c104
  decide +kernel

theorem pass_llrllll : extended.l.l.r.l.l.l.l.ok :=
  Task.join extended.l.l.r.l.l.l.l pass_llrlllll pass_llrllllr

theorem pass_llrlllr : extended.l.l.r.l.l.l.r.ok := by
  apply Task.checked _ 0x73d0aeb475a14
  decide +kernel

theorem pass_llrlll : extended.l.l.r.l.l.l.ok :=
  Task.join extended.l.l.r.l.l.l pass_llrllll pass_llrlllr

theorem pass_llrllrlllll : extended.l.l.r.l.l.r.l.l.l.l.l.ok := by
  apply Task.checked _ 0x1d35a3a3d47a0ec744e5caeb1274baca45eb455d62b0eb418d69acc6ad46b698d9b0da6b41cce999c4d4e99ba5ad8d838733606ba56b598d74c3a7419aad969a8c7a52e91d2d343ad20
  decide +kernel

theorem pass_llrllrllllrlll : extended.l.l.r.l.l.r.l.l.l.l.r.l.l.l.ok := by
  apply Task.checked _ 0x1ad3369cc6cd0
  decide +kernel

theorem pass_llrllrllllrllrll : extended.l.l.r.l.l.r.l.l.l.l.r.l.l.r.l.l.ok := by
  apply Task.checked _ 0x1d2b5b31e91d4e833969b1b26ce363671c359c6b07a50f4b16d669a88f4a5d669a89ad0e9ae661d3b07a8f419ad3672e46c359b30eb1d60eb4784798e8e935caf131e61d3a0d8db519b31b3346b538db18d99b21ad38e4d69b361acd601d3a2f44cd66cc6b474e86374a66b3365a6a3ce203e88d56a9d691c6cc6ccd1ad2ce94d8e6ab5a470d99b3074aeb4780d7256e94cd669b2d351d671c835b530d6d31d0746ab65c9ca3aca0
  decide +kernel

theorem pass_llrllrllllrllrlrll : extended.l.l.r.l.l.r.l.l.l.l.r.l.l.r.l.r.l.l.ok := by
  apply Task.checked _ 0x73aa33536668d6ac72d353665cb41c6daa31cd56ac33643a56b2cd66c6ce360e369d690ea968eb2c5b1ac0
  decide +kernel

theorem pass_llrllrllllrllrlrlr : extended.l.l.r.l.l.r.l.l.l.l.r.l.l.r.l.r.l.r.ok := by
  apply Task.checked _ 0x1bc9d1d22d96738e358d668794397548f297596a26d0eb9723871e63a1ae9c7274f0e9c1bc60b5cb39c723a1c1d2ce97486d3569ad35838d8e6d61c6cc3566b4d46b4d68d69ad06c69b4d669ad35838d83738e45b31b1d2d8e1ce39c3e0d3668ce5c9ce39c1b1b3706c074b3b1d1d238d969ad1b339365a1cad9b1ac6b8e01d33a4ed31d1d8e83728dc6726cb4735ab0e3663719c86b4b9372c71ba1b361b363580dca66ad3969ac3b2e403cbad3369c13d23e9490
  decide +kernel

theorem pass_llrllrllllrllrlrl : extended.l.l.r.l.l.r.l.l.l.l.r.l.l.r.l.r.l.ok :=
  Task.join extended.l.l.r.l.l.r.l.l.l.l.r.l.l.r.l.r.l pass_llrllrllllrllrlrll pass_llrllrllllrllrlrlr

theorem pass_llrllrllllrllrlrrl : extended.l.l.r.l.l.r.l.l.l.l.r.l.l.r.l.r.r.l.ok := by
  apply Task.checked _ 0x74d68f43b1d84da356a6b4d46b2d9359b31acd06e0d69a9d35a1b36364ec6cd06d1b4ead438366c6b4d68e9ad0ecc6ce4763cc0d874e8f43d1363566b4d473393968d9c9ad06c0d6b1f12dd261cb64e87ac761eb066cd0ece2eb1d0b580
  decide +kernel

theorem pass_llrllrllllrllrlrrrl : extended.l.l.r.l.l.r.l.l.l.l.r.l.l.r.l.r.r.r.l.ok := by
  apply Task.checked _ 0x74b4eb7b411d7d120
  decide +kernel

theorem pass_llrllrllllrllrlrrrrll : extended.l.l.r.l.l.r.l.l.l.l.r.l.l.r.l.r.r.r.r.l.l.ok := by
  apply Task.checked _ 0x1d68eb660f5a0fa13ad1d9e26c1eb41eb4235e33c7831dca61d72e463b06be1635ce3939c738360d78e4f1e0c75cb1c074e3a4e9d1d3a06ce6c7a0d8d9ab59a1c366b4d9b071ba30d66c6b635a6b1d35a0d86ce9b47836366b359a1c0e5b1d8b9872d8d686b4f1c9e3c1c6b60d5a72b533600
  decide +kernel

theorem pass_llrllrllllrllrlrrrrlr : extended.l.l.r.l.l.r.l.l.l.l.r.l.l.r.l.r.r.r.r.l.r.ok := by
  apply Task.checked _ 0x6cd8d69ae71ce1e3c186be1635cb39c72381d78f0f830d69af1ce1e3c1b01e8e9d0f47a06b4e9a9d3a1d3a3a741b0d66c6ab6359a9d35a0d83d3a33361ad3a674e874e8f41b03be0b661ad378f05b3075a3f0b3600
  decide +kernel

theorem pass_llrllrllllrllrlrrrrl : extended.l.l.r.l.l.r.l.l.l.l.r.l.l.r.l.r.r.r.r.l.ok :=
  Task.join extended.l.l.r.l.l.r.l.l.l.l.r.l.l.r.l.r.r.r.r.l pass_llrllrllllrllrlrrrrll pass_llrllrllllrllrlrrrrlr

theorem pass_llrllrllllrllrlrrrrr : extended.l.l.r.l.l.r.l.l.l.l.r.l.l.r.l.r.r.r.r.r.ok := by
  apply Task.checked _ 0x768e6e43da0ceb361b3666c1eb41a3c99e49af1e1f063cb39c7230d738e4f1e0c76981c6d698cd8e58e96c6b0e9d1e869b1ab535a6a374c361ad353a743636369d1c0d6d35a369d00da791d31de3c330dac7666071ad8e5b0e66c72c3d3a33361acd8d99c6c0dda3a7406bad8c74793a0cd65c9ad8e36366399c6b07a580
  decide +kernel

theorem pass_llrllrllllrllrlrrrr : extended.l.l.r.l.l.r.l.l.l.l.r.l.l.r.l.r.r.r.r.ok :=
  Task.join extended.l.l.r.l.l.r.l.l.l.l.r.l.l.r.l.r.r.r.r pass_llrllrllllrllrlrrrrl pass_llrllrllllrllrlrrrrr

theorem pass_llrllrllllrllrlrrr : extended.l.l.r.l.l.r.l.l.l.l.r.l.l.r.l.r.r.r.ok :=
  Task.join extended.l.l.r.l.l.r.l.l.l.l.r.l.l.r.l.r.r.r pass_llrllrllllrllrlrrrl pass_llrllrllllrllrlrrrr

theorem pass_llrllrllllrllrlrr : extended.l.l.r.l.l.r.l.l.l.l.r.l.l.r.l.r.r.ok :=
  Task.join extended.l.l.r.l.l.r.l.l.l.l.r.l.l.r.l.r.r pass_llrllrllllrllrlrrl pass_llrllrllllrllrlrrr

theorem pass_llrllrllllrllrlr : extended.l.l.r.l.l.r.l.l.l.l.r.l.l.r.l.r.ok :=
  Task.join extended.l.l.r.l.l.r.l.l.l.l.r.l.l.r.l.r pass_llrllrllllrllrlrl pass_llrllrllllrllrlrr

theorem pass_llrllrllllrllrl : extended.l.l.r.l.l.r.l.l.l.l.r.l.l.r.l.ok :=
  Task.join extended.l.l.r.l.l.r.l.l.l.l.r.l.l.r.l pass_llrllrllllrllrll pass_llrllrllllrllrlr

theorem pass_llrllrllllrllrr : extended.l.l.r.l.l.r.l.l.l.l.r.l.l.r.r.ok := by
  apply Task.checked _ 0x6b974b935a6b61ad35a0c6bd2e4472eb4e3913c82eca5b1c726cd3535c9ad0de390db0dab1c70dad351c6c6b07a50f2975948f9297965268
  decide +kernel

theorem pass_llrllrllllrllr : extended.l.l.r.l.l.r.l.l.l.l.r.l.l.r.ok :=
  Task.join extended.l.l.r.l.l.r.l.l.l.l.r.l.l.r pass_llrllrllllrllrl pass_llrllrllllrllrr

theorem pass_llrllrllllrll : extended.l.l.r.l.l.r.l.l.l.l.r.l.l.ok :=
  Task.join extended.l.l.r.l.l.r.l.l.l.l.r.l.l pass_llrllrllllrlll pass_llrllrllllrllr

theorem pass_llrllrllllrlr : extended.l.l.r.l.l.r.l.l.l.l.r.l.r.ok := by
  apply Task.checked _ 0x6bcb1367235d26cd343674e8ec743b1e61d8f30361b3a5c9d8e8e9c1d06ce9d1a74e8e986366b96303c67a38db0d1e33a7469b6187a744e36b635b0d9d31b3a6075ad3a03d29c6d69ad1b398d9cc0ee900
  decide +kernel

theorem pass_llrllrllllrl : extended.l.l.r.l.l.r.l.l.l.l.r.l.ok :=
  Task.join extended.l.l.r.l.l.r.l.l.l.l.r.l pass_llrllrllllrll pass_llrllrllllrlr

theorem pass_llrllrllllrr : extended.l.l.r.l.l.r.l.l.l.l.r.r.ok := by
  apply Task.checked _ 0x1d35bc73a0c36f449add3310fe8587e8f42c0f31d84f859ec2c74f23a63af8586b639738ceb46cd683038d69bb1b360cd986cb58e96c1f6169b4366c6b4d4e9ad0e36c06ed1ce807368e93ad1d682d9cb661ad396875a3d2ad063572ded063975a71d2235f1274172e4e2e9a9e871b61ad69a8e3706e92d3960c1fe859eb42d05a7e8bd84da0bd6843e6d1d3c8768f5066ce5b0d69cb43ad1d5830ebd12d66c5d63a10b3ad35a3a4ec5361d6617a281d8e88
  decide +kernel

theorem pass_llrllrllllr : extended.l.l.r.l.l.r.l.l.l.l.r.ok :=
  Task.join extended.l.l.r.l.l.r.l.l.l.l.r pass_llrllrllllrl pass_llrllrllllrr

theorem pass_llrllrllll : extended.l.l.r.l.l.r.l.l.l.l.ok :=
  Task.join extended.l.l.r.l.l.r.l.l.l.l pass_llrllrlllll pass_llrllrllllr

theorem pass_llrllrlllr : extended.l.l.r.l.l.r.l.l.l.r.ok := by
  apply Task.checked _ 0x7a3a6c6d360db34d683c95cbd1ce1eb418e5d2b5c9e47488e5da7474891c3a6b6c61ae6359cd8c1e53ca356f429aadb141be525383a674c6d6987272d9d135356d31ad435ab948d0
  decide +kernel

theorem pass_llrllrlll : extended.l.l.r.l.l.r.l.l.l.ok :=
  Task.join extended.l.l.r.l.l.r.l.l.l pass_llrllrllll pass_llrllrlllr

theorem pass_llrllrllrllll : extended.l.l.r.l.l.r.l.l.r.l.l.l.l.ok := by
  apply Task.checked _ 0x1d8b9397236d19c9cb643969a9cb9351e969986e1ad538c6cb351d8ce4e5a36b5471e31cce4356b31b46e1cce1b38d86cd34d99b1b30e95ce239ac356b34746c35a99b1b3039aae5a6a0d59cb4d46b334e671ac6b306c355cb4c6ad66686c73a8c0
  decide +kernel

theorem pass_llrllrllrlllr : extended.l.l.r.l.l.r.l.l.r.l.l.l.r.ok := by
  apply Task.checked _ 0x73636c6ce5839b1cda0d9b86cd836c6d1acd395a8dc71c9b38dc3c701b6368d9b1b39c681ce36b1ae50e674e80d66c7333b1c68dd2c1acd8d69d06cd98d9b06ce36c761cc6cda6e50db0ec7074e33b4c7474c0da6c72cdb1c7235d2c0e66b4da1ccda700
  decide +kernel

theorem pass_llrllrllrlll : extended.l.l.r.l.l.r.l.l.r.l.l.l.ok :=
  Task.join extended.l.l.r.l.l.r.l.l.r.l.l.l pass_llrllrllrllll pass_llrllrllrlllr
