module

public import PeakReview.Proofs.BoxSmall.Part072

/-! Appendix B, small tree. Each hexadecimal instruction word describes one subtree
in preorder, low bit first. Its leaves are checked by reduction. This file covers
7790 leaves, numbered 565239 through 573028 from left to right. -/

@[expose] public section

namespace StatePeaks.Proof.FastBox.Direct.SmallProof

set_option maxHeartbeats 12000000
set_option maxRecDepth 16384

theorem pass_llrllrlrrrll : small.l.l.r.l.l.r.l.r.r.r.l.l.ok := by
  apply Task.checked _ 0x1ce39b9c0dcc6cf186cda70ec71b8d6d8371b8039c737381b36369cce71b00da6cf8781b3636e1b706e6e0dce01cdc38dc70e9d1cc6d8db0e7039c726d1b1b8e6d0d9c6d366cc0e6e1adb036c6b5a1b35a35acd81cdb0d9b6006cd68d66d8e371c0d66b46ccd371b61ce1b8dc3600e71b6386d38d9b8d86d0738db1c399ad8d81b398d8f1e1cd6ce0e6d981b39c0d67331b1ae98dc8e9d0e5ccdc6386b591b93a0d66b0366c78ce7468d9a1b34d99ce31b00
  decide +kernel

theorem pass_llrllrlrrrlr : small.l.l.r.l.l.r.l.r.r.r.l.r.ok := by
  apply Task.checked _ 0x1d8d9b4d839d836cda1b3969ad0763b03b1ce707c3b07366c366cd0ed1d80
  decide +kernel

theorem pass_llrllrlrrrl : small.l.l.r.l.l.r.l.r.r.r.l.ok :=
  Task.join small.l.l.r.l.l.r.l.r.r.r.l pass_llrllrlrrrll pass_llrllrlrrrlr

theorem pass_llrllrlrrrr : small.l.l.r.l.l.r.l.r.r.r.r.ok := by
  apply Task.checked _ 0x6f18d9f0f036e1b781e371b60f1e36c0736c39cd836c7336c6c1b8db1b63600
  decide +kernel

theorem pass_llrllrlrrr : small.l.l.r.l.l.r.l.r.r.r.ok :=
  Task.join small.l.l.r.l.l.r.l.r.r.r pass_llrllrlrrrl pass_llrllrlrrrr

theorem pass_llrllrlrr : small.l.l.r.l.l.r.l.r.r.ok :=
  Task.join small.l.l.r.l.l.r.l.r.r pass_llrllrlrrl pass_llrllrlrrr

theorem pass_llrllrlr : small.l.l.r.l.l.r.l.r.ok :=
  Task.join small.l.l.r.l.l.r.l.r pass_llrllrlrl pass_llrllrlrr

theorem pass_llrllrl : small.l.l.r.l.l.r.l.ok :=
  Task.join small.l.l.r.l.l.r.l pass_llrllrll pass_llrllrlr

theorem pass_llrllrr : small.l.l.r.l.l.r.r.ok := by
  apply Task.checked _ 0x7c3ad35a0f0fce135e8879738e6c26ba744139c7b0e79e3c3c7803d1ecf840f473c87f8580f386cde8f41c1d8ef44e075a366f8337a1c0fd85a7a2d0078af453b1acdcb91c1766c3ad08ed8766bc41ec1da3b3c582793c8cea7c59846f47a0e3aad69a870dab6471e237a271b5a6a74d68386e538dad1837c19bd0e1e52ea91ad27ac2bd14d9ac6b361d9c359b381f446b4d4e935d20f1569adc4b401fa167ac2c3eb42b3ba744e1da61607669e393d6830ecd08
  decide +kernel

theorem pass_llrllr : small.l.l.r.l.l.r.ok :=
  Task.join small.l.l.r.l.l.r pass_llrllrl pass_llrllrr

theorem pass_llrll : small.l.l.r.l.l.ok :=
  Task.join small.l.l.r.l.l pass_llrlll pass_llrllr

theorem pass_llrlrll : small.l.l.r.l.r.l.l.ok := by
  apply Task.checked _ 0x79c2e71b978f0f80df0b9c78dd81e70079c0db1ba1d9a3ce0dad1d9b035b1b60ea675a3b21b36078e3e49cce61d35a06bc786f0de07d1e80dc72e4f19c8e6731d38ec6035cb66c3e381b3566cd39680d9b1f0e70e7383746e8739d01b3c6731ccd1d38e9c3a71a06e8da8e6731ccf11b8dc3a71d8e039ad580dcb66c6cd846ecd8d9a396cd01f0cf1d84d67363a23678f0dc6e0f8e06cd726a6cd39400
  decide +kernel

theorem pass_llrlrlr : small.l.l.r.l.r.l.r.ok := by
  apply Task.checked _ 0x1e70bc76b07c0dc6e1f60fc0e71635a6cb647699b6306b4d66b0ec75680ed8d87d1e072e9a3d3606e53b1b4cd90d59b34d501cf0deb429f84db34d1d91d3301ad397c3e0f81d4ea3c9e61d8ec035a6cd3e1788d69e63cc3b1d803b51d680
  decide +kernel

theorem pass_llrlrl : small.l.l.r.l.r.l.ok :=
  Task.join small.l.l.r.l.r.l pass_llrlrll pass_llrlrlr

theorem pass_llrlrrl : small.l.l.r.l.r.r.l.ok := by
  apply Task.checked _ 0x7b39c1d9e8f403d6e0eb9c036d8798d6cdc06cf47839c6e39b03e1f06e371b60f1b3701b68dad0e9ae61b635b3006ec37e1e700e9cce71e07c7387c0f471cd8e730f1e1e37000f169cd8b66c4738e6371b1ce1b8d886ce5cc72f1b03b0dcd870d9ccd8f1b1cd81b86cd9acd83b03672f1c3c71e3701cda9ad39681b9ba0ee06cf873873707a39c39b036b969a8366b4d68e5c9cb907600
  decide +kernel

theorem pass_llrlrrr : small.l.l.r.l.r.r.r.ok := by
  apply Task.checked _ 0x1f66c0fb80e7a6cd81e3b603976273638e6c4738e70de26c78e1b636c39b01b3636738e783c73c06d8366c6e7a06ce71e1cf0f036d580d69cf1e1e3e039e8e9d01ad3673c2f846cd69ad1e4e800
  decide +kernel

theorem pass_llrlrr : small.l.l.r.l.r.r.ok :=
  Task.join small.l.l.r.l.r.r pass_llrlrrl pass_llrlrrr

theorem pass_llrlr : small.l.l.r.l.r.ok :=
  Task.join small.l.l.r.l.r pass_llrlrl pass_llrlrr

theorem pass_llrl : small.l.l.r.l.ok :=
  Task.join small.l.l.r.l pass_llrll pass_llrlr

theorem pass_llrr : small.l.l.r.r.ok := by
  apply Task.checked _ 0x1fc30fe8f9079c039c3f0beb047db07bc1e1e39b60f03673c783c73c0e74758e86e39d007c3b1cf85bc301e8ee4e31e660f474ea01d3e39c2f840
  decide +kernel

theorem pass_llr : small.l.l.r.ok :=
  Task.join small.l.l.r pass_llrl pass_llrr

theorem pass_ll : small.l.l.ok :=
  Task.join small.l.l pass_lll pass_llr

theorem pass_lrlllll : small.l.r.l.l.l.l.l.ok := by
  apply Task.checked _ 0x1ca
  decide +kernel

theorem pass_lrllllrl : small.l.r.l.l.l.l.r.l.ok := by
  apply Task.checked _ 0x1b8b5a75134db86e8e9e419cd35b6c2728d56e2e539509ae4ea8a3a556b4b5b89a8ea2f2a948
  decide +kernel

theorem pass_lrllllrrl : small.l.r.l.l.l.l.r.r.l.ok := by
  apply Task.checked _ 0x764b96c9374bb245cb96935b8791cdb0e39e1b4396d20e1e46ec97648b955cad9c6cb71238d5ad24e536aa5470f20
  decide +kernel

theorem pass_lrllllrrr : small.l.r.l.l.l.l.r.r.r.ok := by
  apply Task.checked _ 0x771cdb80f3839c6b668d5e33341e7036c6d7c21b70dc72f1b80dc733ce0733c73839cdc1b86e36d0e6e1cdb400757c2f36c11caf8e176d1c206ee17746ddc208ddc6dc82ef85e708dd2e904397c1cda2c737838d9b68736c0db1cb69a1ce1d3a8878db90db0f48da9b5163c736e06ce71d0d9b1b636c366e37006e39b5a06d7c2374bb243979346ab5a9072cb9cf071ce268e7165b4da36367435343a4ea75103bba8537a9280
  decide +kernel

theorem pass_lrllllrr : small.l.r.l.l.l.l.r.r.ok :=
  Task.join small.l.r.l.l.l.l.r.r pass_lrllllrrl pass_lrllllrrr

theorem pass_lrllllr : small.l.r.l.l.l.l.r.ok :=
  Task.join small.l.r.l.l.l.l.r pass_lrllllrl pass_lrllllrr

theorem pass_lrllll : small.l.r.l.l.l.l.ok :=
  Task.join small.l.r.l.l.l.l pass_lrlllll pass_lrllllr

theorem pass_lrlllr : small.l.r.l.l.l.r.ok := by
  apply Task.checked _ 0x6f85e6c23635ac92
  decide +kernel

theorem pass_lrlll : small.l.r.l.l.l.ok :=
  Task.join small.l.r.l.l.l pass_lrllll pass_lrlllr

theorem pass_lrllr : small.l.r.l.l.r.ok := by
  apply Task.checked _ 0x1b8daf84369ae42fb83e07cf1de207b01e783ce0e71b636d079c0f873c3673701db91ad7206dc8daf10e71b4d7286ce58d731b633903ba53728074cf62738a35b3689a6db0b5a733a684d9b4507388
  decide +kernel

theorem pass_lrll : small.l.r.l.l.ok :=
  Task.join small.l.r.l.l pass_lrlll pass_lrllr

theorem pass_lrlr : small.l.r.l.r.ok := by
  apply Task.checked _ 0x1f613d9b08
  decide +kernel

theorem pass_lrl : small.l.r.l.ok :=
  Task.join small.l.r.l pass_lrll pass_lrlr

theorem pass_lrrlllll : small.l.r.r.l.l.l.l.l.ok := by
  apply Task.checked _ 0x6cd35ce23770e3a471bc5a6a3ad286d8f0e91b68db0e936e1ba61c835ca6738ce6e86c4da5754a0
  decide +kernel

theorem pass_lrrllllrllll : small.l.r.r.l.l.l.l.r.l.l.l.l.ok := by
  apply Task.checked _ 0x1dd13b88e5bc93c9e472e6e13b4838779290d99b670db8f036c1ad74e86e3b1d0706e938d8d6733706ba78706ccd8e666d83666ce358dc6c3681cda35cce60d9d1acdc66d38073a74764ec80d99adb913a35b24d6ce361d1d9a3a0d80dc378719cdb22d91acb5cb1aa38b72a947a36bc60e6e3572d039b0e6cd61ad8e6e1e1b8e39b806de4873ad0d720e973370c72e51ad6cc635b21ad5ca6a1a74dac38e4e52e747386d39b069cb4d68e3a474a8f2a886d72a0
  decide +kernel

theorem pass_lrrllllrlllr : small.l.r.r.l.l.l.l.r.l.l.l.r.ok := by
  apply Task.checked _ 0x6f0f88db1c6e8e9d0dc1b8e371bc86cd8dc672d701c0da6e707333c7c1b73806e339c365ce8d83973a1bc1b1ccd9c396b4e0ec7436af21ce8d9ac00db5c9e40e66e31ab5d31c46d33673741c396ccdd30c1ae7940
  decide +kernel

theorem pass_lrrllllrlll : small.l.r.r.l.l.l.l.r.l.l.l.ok :=
  Task.join small.l.r.r.l.l.l.l.r.l.l.l pass_lrrllllrllll pass_lrrllllrlllr

theorem pass_lrrllllrllr : small.l.r.r.l.l.l.l.r.l.l.r.ok := by
  apply Task.checked _ 0x1f0f37038f47a1b70372738ee1d905e366c35b1bc38dc71b78036c0
  decide +kernel

theorem pass_lrrllllrll : small.l.r.r.l.l.l.l.r.l.l.ok :=
  Task.join small.l.r.r.l.l.l.l.r.l.l pass_lrrllllrlll pass_lrrllllrllr

theorem pass_lrrllllrlr : small.l.r.r.l.l.l.l.r.l.r.ok := by
  apply Task.checked _ 0x1e2e4e5cdb823792738ee277105ccd69d94386de48b5ae536951c0
  decide +kernel

theorem pass_lrrllllrl : small.l.r.r.l.l.l.l.r.l.ok :=
  Task.join small.l.r.r.l.l.l.l.r.l pass_lrrllllrll pass_lrrllllrlr

theorem pass_lrrllllrrllll : small.l.r.r.l.l.l.l.r.r.l.l.l.l.ok := by
  apply Task.checked _ 0x1cd7623726e38e78f90780e5b9e0c6e3b1cd6e20f0db46cbc5e268721b70e371b7239ad981b839c6e4dd23a741b1d3963789ad6b10dbc19b8e9b583c1b35722c6f18cf1e1b58db06d835a99ad320d9ad00
  decide +kernel

theorem pass_lrrllllrrlllr : small.l.r.r.l.l.l.l.r.r.l.l.l.r.ok := by
  apply Task.checked _ 0x1b787780e786dc39cf039b1bc3b1b71cdc003c7e0738e7706f87c0dc6e3730ee36d003be2378bce101e39cf80dc6e3c6e6e00e6e1bc4dc73b01b5ce0e6d98371cf81b63a366d86ce71ce01b366e43666b4da01b3639cdb83ce078de0db1ad8738dc6b68078dbc0f3839c6d8dcb41e70369b3986b9c6c1b34e71b1cd360d6ad36000
  decide +kernel

theorem pass_lrrllllrrlll : small.l.r.r.l.l.l.l.r.r.l.l.l.ok :=
  Task.join small.l.r.r.l.l.l.l.r.r.l.l.l pass_lrrllllrrllll pass_lrrllllrrlllr

theorem pass_lrrllllrrllr : small.l.r.r.l.l.l.l.r.r.l.l.r.ok := by
  apply Task.checked _ 0x78e72dc780f1d8ec39b86cf1b73006b9e0d6c6d1ce371b8399cf239c00e6dc8737708dcc72db180
  decide +kernel

theorem pass_lrrllllrrll : small.l.r.r.l.l.l.l.r.r.l.l.ok :=
  Task.join small.l.r.r.l.l.l.l.r.r.l.l pass_lrrllllrrlll pass_lrrllllrrllr

theorem pass_lrrllllrrlr : small.l.r.r.l.l.l.l.r.r.l.r.ok := by
  apply Task.checked _ 0x6dc39e0dc7373c06f0dd1cde300
  decide +kernel

theorem pass_lrrllllrrl : small.l.r.r.l.l.l.l.r.r.l.ok :=
  Task.join small.l.r.r.l.l.l.l.r.r.l pass_lrrllllrrll pass_lrrllllrrlr

theorem pass_lrrllllrrr : small.l.r.r.l.l.l.l.r.r.r.ok := by
  apply Task.checked _ 0x6cf1bc0f1cdbdc01ce7e206e8e6edc10de873c58dc9b70b66d100
  decide +kernel

theorem pass_lrrllllrr : small.l.r.r.l.l.l.l.r.r.ok :=
  Task.join small.l.r.r.l.l.l.l.r.r pass_lrrllllrrl pass_lrrllllrrr

theorem pass_lrrllllr : small.l.r.r.l.l.l.l.r.ok :=
  Task.join small.l.r.r.l.l.l.l.r pass_lrrllllrl pass_lrrllllrr

theorem pass_lrrllll : small.l.r.r.l.l.l.l.ok :=
  Task.join small.l.r.r.l.l.l.l pass_lrrlllll pass_lrrllllr
