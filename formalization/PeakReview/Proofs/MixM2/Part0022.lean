module

public import PeakReview.Proofs.MixM2.Part0021

/-! Mixed root 2, leaves 387750 through 405682 of the proposed subdivision.
The unsigned trace checks both children even if an earlier guard could have closed their parent. -/

@[expose] public section

namespace StatePeaks.Proof.Mesh.Fast.M2

set_option maxHeartbeats 40000000
set_option maxRecDepth 32768

theorem part_lllrrllrl : start.l.l.l.r.r.l.l.r.l.ok := by
  apply Work.checked _ 0x6d35a36b46d60e716cd8396b926b92e71738b11b4da1ba3a72d0b710d6c9ad6a46ce1cdd0b6706e2d94b9b16c6cd8b913716738b16d8db0b64d9b45b888d6c9ad5a90d69cda33686cb4e6c5c9cb41736d08366d6368b6711b9c5ce20
  decide +kernel

theorem part_lllrrllrr : start.l.l.l.r.r.l.l.r.r.ok := by
  apply Work.checked _ 0x1b36366c366c6e2d3658359ad86b668366c6cd86cd8d66c1b5a36b40d9cb1b35872d35b16e2366b41ad8d6d0d9b1ad681b8b396396a7368b90e745c9b8b1ad4ad94e6d856e28366c6cd86cd8e566b00d66c738b937161cb34d69ab41b5a36b06cd3659ac35a6cace560dac6c1ad3656a35a6b435a6b46b4359ac6cd61acd63583a715ca738ad46cad94db1b3615ce286cad4e6d15b28d69acd2b6506cd3569cac3569ad35600e716c9b39d0dc36ad1b56846cb535746b4731b58ea20
  decide +kernel

theorem part_lllrrllr : start.l.l.l.r.r.l.l.r.ok :=
  Work.join start.l.l.l.r.r.l.l.r (by decide +kernel) part_lllrrllrl part_lllrrllrr

theorem part_lllrrll : start.l.l.l.r.r.l.l.ok :=
  Work.join start.l.l.l.r.r.l.l (by decide +kernel) part_lllrrlll part_lllrrllr

theorem part_lllrrlrll : start.l.l.l.r.r.l.r.l.l.ok := by
  apply Work.checked _ 0x1cd669ad35a1ad3535a6b40dd1ba0f1b3359b0d65ad3581da9d40e6b4d68dc6c4d69ad1cec3708735a6b4733626b4d68d9b106ce9b90d69ad1b3626b4d68d9b10f1acd366c4d69a9b3620371d37306b4d35a6b435a66b4d681ad8d74d0736e43669ad35a1b335a6b0371d4e81b3a7435a6b473a3626b4d68e66b10d9ce86b4d6366c4d69ad1b3620e74dcc1ad35a359b18e56a6b46cb93968873750d69ad1b3626b4d6366c4035a6b46b4d6871b363706cd8d69359b1b362366d0f4ea1b3606b4d5b435a6b4da0e70d9b1ce0d69b46cd89ad368da46d374873c36a9d50da6d00
  decide +kernel

theorem part_lllrrlrlr : start.l.l.l.r.r.l.r.l.r.ok := by
  apply Work.checked _ 0x1b4d8d69d934369b1ad3a9a0d69ac6b4d686b4d68d69ad03b1d96c9b2d9074ecb64d9681b3635a6d0da6c6b4da039762764f11d3b0ec7609cba4ec9d88e9d84762ec4e968f31e707663ce04e969d2d1e63cc21cd69ad1d8ec39d826b4d68ec761cec10d69d934770f383b1d09ad3b268f3879879c3b040da6c6b4da1b4d8d9b41acd68d66b435ad1b35a06d36ad3583a67359a0da6c6b4da1b4d8d69b406cea748cd9cc6366b466cd8c39ac6b4d68e71d3a135a6b46c86b4e9a3cce61d6c135a6d1d6880e6ad46d5a85b4d68da6ad431ad935a3cc761b1359ad1d3236b4a6c359ac6cd89ad35a3a66c46d53681b6a370e36a6ad46b5356a1b835a99ad31b361ad35a3a9b1356b46c8da9b00
  decide +kernel

theorem part_lllrrlrl : start.l.l.l.r.r.l.r.l.ok :=
  Work.join start.l.l.l.r.r.l.r.l (by decide +kernel) part_lllrrlrll part_lllrrlrlr

theorem part_lllrrlrr : start.l.l.l.r.r.l.r.r.ok := by
  apply Work.checked _ 0x6cd8d9b0d9b1b360dc73a0d9b1b361b36366c1ad35a35a6b60366c6cd86cd8d9b06b4d6c369ab41b36366c366c6cd835b1b361ad8d9b00d9b1b361b36366c1d368d69ad06cd8d9b0d9b1b360d69ad1acd681b36366c366c6cd8369ab46b4d5b0366c6cd86cd8d9cb06cd8d9b0d9b1b3600d97389cd8b66c4738b99366c5b8db420d9b1ad366c35a6b41b66c1b8dc366c3d3a186cd8d69ad1b5a0d6cd8369ae46cd86e3630732e7136d1b685b362365b26d68dad0b66c40
  decide +kernel

theorem part_lllrrlr : start.l.l.l.r.r.l.r.ok :=
  Work.join start.l.l.l.r.r.l.r (by decide +kernel) part_lllrrlrl part_lllrrlrr

theorem part_lllrrl : start.l.l.l.r.r.l.ok :=
  Work.join start.l.l.l.r.r.l (by decide +kernel) part_lllrrll part_lllrrlr

theorem part_lllrrrllllll : start.l.l.l.r.r.r.l.l.l.l.l.l.ok := by
  apply Work.checked _ 0x732e53ce363669b0735a6b46cb641cce639c760e6cd68d9b206d969b99a0dab58e6b3407d1e1d0ea3b19b1ae9d19b239a1d8ec398d738e3661b03d4db343a9d9b00359b36399ce0d9d61bb036a6b63740db1d99b073b3636603b346cd8d98db3611b399cc3a9b36581e9d6683aea00d9ad2d9a46cc78c6cd8d3986cd9a5b348d98e6366c6c9cc1ad365a2d726cb44d69b45ad35a88b66b46cd359ad0668d6696b3589b4d8b69ad116ad98a35b26cb645ad4d96c89ad35a8b69ad445b3635a6b90d9b1ad365a83346b35a2d66b44da6b516d356a22d9a6cd8580
  decide +kernel

theorem part_lllrrrlllllrl : start.l.l.l.r.r.r.l.l.l.l.l.r.l.ok := by
  apply Work.checked _ 0x1ad365a2d69b2c4da6d16d3688b665b349acd62d66b11359a5b349b4d8b69ad116cd65ac88d9ac5b3589b368b66c45b34b669369ac5b35889b34b669369ad16d3688b66ccb66910d96c9a5b38b6713626b532d97326c46cb64cb66c5b389b1356a65ce2e713620
  decide +kernel

theorem part_lllrrrlllllrr : start.l.l.l.r.r.r.l.l.l.l.l.r.r.ok := by
  apply Work.checked _ 0x6b761ad686e37039ccd8e71ce06d69b340da9b39b0db1ce1d9b01cd6c6cd8ec701e66c6cc39c731ce3b00f36c1e1ad4c6e7338e60dad0d67326d40e71b86ce6c1cd9b43cd81d3666cd86b643669d986b3b20e71ad4d6878da6b4075d8f06f0dd80d6c6b4d68d69b10e71bc6359a3d8786b35a039d8f0f18f1d878ec3c06b535a6c5cb4d621b96c7638e60d69b362d9b10373c73ac1d8f6072ec7273406f38f839f06e01b34e9d1c5b28e69ce32d94369d8ec3c70cd9ad1866cec787319b363420736398d9b1cd835ad86cd9a1b8da86d9b0d9b036c6cd8e5b306cd69b3681e9ad8366ad643b86da073a3969d0e6d1b368e0dcb78397306cd9b1acd827a6dc0e6b66100
  decide +kernel

theorem part_lllrrrlllllr : start.l.l.l.r.r.r.l.l.l.l.l.r.ok :=
  Work.join start.l.l.l.r.r.r.l.l.l.l.l.r (by decide +kernel) part_lllrrrlllllrl part_lllrrrlllllrr

theorem part_lllrrrlllll : start.l.l.l.r.r.r.l.l.l.l.l.ok :=
  Work.join start.l.l.l.r.r.r.l.l.l.l.l (by decide +kernel) part_lllrrrllllll part_lllrrrlllllr

theorem part_lllrrrllllrl : start.l.l.l.r.r.r.l.l.l.l.r.l.ok := by
  apply Work.checked _ 0x1d3b66c1ed076cc3d606d9b0ecd8da6c0eb47339c366c760369d9b1b8d81cece39c6c00e78bc4e6d8d9ce076d06d9b1ce3b03ce66c00d5b26b62d9b11ae4d721b35b236c46b5366c5b36235a9b0d9ad1c86b4b64d9b16cd88d96c9b2d90da6b4b5a46b6367382356a6cd8b66c46ad4d5a86cd96c8d6906cd8b66c4d6c5b362393696b626cb66c4732366b45b4d689acd68b5a6b4469ad2d9b13696cd62350d9b16cd89b362d9b11b26cd8b66c4d9b16cd88d9ce191b4d68b66d1369ad16cda234d9b16cd89b4d68b69ad11ad8c80
  decide +kernel

theorem part_lllrrrllllrr : start.l.l.l.r.r.r.l.l.l.l.r.r.ok := by
  apply Work.checked _ 0x1e36dc3c1e6cd83e03b90ec66cdb0db06b9c36c3a6d86e1b8d9ad806d8dac39b0f386cd836c6d86cd8ec1ce8d69ad81e35cc6b660ed368074e5b70e0f1738c6cdd0f0dad1b873600d9b16cd89b362d9b116b62d9b1366c5b362346cda2d9b44d9b45b3622d9b16cd89b362d9b4461b362d9b1366c5b3622d9b16cd89b362d9b11a366c5b3626cd8b66c45b362d9b1366c5b362341b362e71358b6c5cd89b2d9139c5ce26c5b362d9b135688e716c9a5cd8b9c4d5a26cb64cb66c5b3626b440
  decide +kernel

theorem part_lllrrrllllr : start.l.l.l.r.r.r.l.l.l.l.r.ok :=
  Work.join start.l.l.l.r.r.r.l.l.l.l.r (by decide +kernel) part_lllrrrllllrl part_lllrrrllllrr

theorem part_lllrrrllll : start.l.l.l.r.r.r.l.l.l.l.ok :=
  Work.join start.l.l.l.r.r.r.l.l.l.l (by decide +kernel) part_lllrrrlllll part_lllrrrllllr

theorem part_lllrrrlllrll : start.l.l.l.r.r.r.l.l.l.r.l.l.ok := by
  apply Work.checked _ 0x738d9acd60d9a69ae39730d6c439ad343669b34e6935135a636b3586d66c1b3b0d5b360d9b44dd86e86cda21ce399d8c6d274cec6c35a41ad368d9ac738d68d86cd2738e71ae1ccd836690e71b336621b2e58d683669a6cd98d1ad3366cc61ad3336586cd692b5ac96269b4dc35369b1a8dc6d19b3630d66b46c5b2dc35b30e626cd8b366c50d9ae4d68d6a196ce5c9ad1ad3568326cd69ac6ad0ad9ad3635a6c146d364cdb26cd8c68cd6b25b365a6d09a0d0dc6cc71b26d3351accd6c9b0d35a5acd8c6c3669c36996cd4a4d90
  decide +kernel

theorem part_lllrrrlllrlr : start.l.l.l.r.r.r.l.l.l.r.l.r.ok := by
  apply Work.checked _ 0x738e6760dc6b60d9b5a1b34cd9cc6d06e374703667330e66c738e6c61d6c3b3607366c3b1d6c07366cc39c6d8e0d9ce1acd686d8d69cb40ed1d9b06d34db1b6206b4d68d69d0d69c6b4da0366c66d8c6cd8cd9b186b4b66c636696cd8c1b34cd9b468d9a66cd8d0d6b471ab668d06cd86d8da3c6cd68366c71b36360db1b1b635b06cd634d9ad86836c6b46c9b636b0e711b398d366c61ccd9c34e71b38dc1ad88d71b469ad8d9b0d035d31b40d9b1c6d26b1b39d0e6c39c6cda1cd8397269cb9306b9355b36235ac356ac4d4e67346cd8cd9b1a1ad359ac1d2b69935a59b358cc3666b93606b34d6680
  decide +kernel

theorem part_lllrrrlllrl : start.l.l.l.r.r.r.l.l.l.r.l.ok :=
  Work.join start.l.l.l.r.r.r.l.l.l.r.l (by decide +kernel) part_lllrrrlllrll part_lllrrrlllrlr

theorem part_lllrrrlllrr : start.l.l.l.r.r.r.l.l.l.r.r.ok := by
  apply Work.checked _ 0x78e3d837c383ec31f63c1ec7300da71b8d69cd839b34373709f136738e6884d78e1ce366e1cd81ba71e8f06cdcec03bb1d83786ec03ec78378ec06ce9c738732e51cd39c367241b3e2768ec397607b1e0ed1d8762ec403789f1c707c4d9cd39923ec783c1b399b1cce626e64006d9d87366e075a1cdc9ad420
  decide +kernel

theorem part_lllrrrlllr : start.l.l.l.r.r.r.l.l.l.r.ok :=
  Work.join start.l.l.l.r.r.r.l.l.l.r (by decide +kernel) part_lllrrrlllrl part_lllrrrlllrr

theorem part_lllrrrlll : start.l.l.l.r.r.r.l.l.l.ok :=
  Work.join start.l.l.l.r.r.r.l.l.l (by decide +kernel) part_lllrrrllll part_lllrrrlllr

theorem part_lllrrrllr : start.l.l.l.r.r.r.l.l.r.ok := by
  apply Work.checked _ 0x1b67236738e36c7039c6c6e36d0d86cda3c369d1c1ae9d839c36cd8dc61b66c733606d36835a9ad474d686b4d5a8d9ad00eb58d5a9cb36603cd8b4766c66c87397233ad135a6b466b48d69ce39c1ab39c7381cd68766c39c72391b35a3366c607968366c76c1b3b0ec1b38ec3671d81b35cc6d83d1e0e6763a366c6d8399b63b01b65b0d6835a6b46b4d686b4d68d9ad035b6386db1c1b4e3b19ac73360d9b5b01ad35a35a6b435a6b46cd68076668d6b4cd983b3346b535a66cc06ce70e3c4d96c9cce39c1ab5366c6cc1cd68738e70d9b0e61b4da36366c6c0d9ce19ac9b2d359b0d5a9b360d8d9ab1b0d69b1ad3603b33647666c80
  decide +kernel

theorem part_lllrrrll : start.l.l.l.r.r.r.l.l.ok :=
  Work.join start.l.l.l.r.r.r.l.l (by decide +kernel) part_lllrrrlll part_lllrrrllr

theorem part_lllrrrlrllll : start.l.l.l.r.r.r.l.r.l.l.l.l.ok := by
  apply Work.checked _ 0x73668da6b60da6d8366c73360d9b1b46cd6c1b34d9b0d9a6cd81ce369b4369b60366c71b93378c686cd68d69b46b4da06d789e33780d9b0d9cb6981b38dd871a7330d9b1c72cd60d9d8e3760ec71b06cd689cd789cb780d9ad4035b274369b61ce1b3639b41ad364d96b62369ae4366c6b4d681b364d696cd88da6b90d9ad1ad35a0da5a6ab546b5365b21cd9cb60e4d9ae441a399b1cdc1cd8d86dc371b0e6cd873701b6b4366d43a66b439b5a1b386e360dcb70ec71b06d3665b321e9ad8366b506cd9b1b360d9b2d9136d35b06b4da806b6635a1cd8e3738366c7361b8c366d1cd878b476d0e6c366d0db5a1b278c0d0
  decide +kernel

theorem part_lllrrrlrlllr : start.l.l.l.r.r.r.l.r.l.l.l.r.ok := by
  apply Work.checked _ 0x1b370dc366c7360e6c6d31b3706b66c0e9b46cd8d1b36b41e2d9b06ce5b48e6d1ab635a6d036da19e20b96e26cda38d9b1b81ce2e718d69ad1ce1cb9d0139b1c6c6cd8e6c3586cd8dc358dc66cd86e33905ad39c66c3969b3638d608
  decide +kernel

theorem part_lllrrrlrlll : start.l.l.l.r.r.r.l.r.l.l.l.ok :=
  Work.join start.l.l.l.r.r.r.l.r.l.l.l (by decide +kernel) part_lllrrrlrllll part_lllrrrlrlllr

theorem part_lllrrrlrllr : start.l.l.l.r.r.r.l.r.l.l.r.ok := by
  apply Work.checked _ 0x1af136c66cd8dc0f19b363706cdc39c366c6cd80d36e46e4dc5cd8c13a6b9b1c1cb639b871b9b01d31ba372d08db19b8db0dc1b3a7436c369ad86cd8c6e39ad01b68dad0e6c399b1b37035b1ad86cd8d9b073a35a6b606cdb0d66cd86c06ccd9b0d5b306b7139b871b8e637039b19b363c1cda369b360e6e0d9b1b4d680ea741ae6c70e6c71b3639b036c71ce6c1b8e639b0f183669b361b3366837278b9b1872e6c70e6c71b9b01ad4e80
  decide +kernel

theorem part_lllrrrlrll : start.l.l.l.r.r.r.l.r.l.l.ok :=
  Work.join start.l.l.l.r.r.r.l.r.l.l (by decide +kernel) part_lllrrrlrlll part_lllrrrlrllr

theorem part_lllrrrlrlrlll : start.l.l.l.r.r.r.l.r.l.r.l.l.l.ok := by
  apply Work.checked _ 0x1ad368b5a9b44d9b16cd88b56a5cad3573226b4b69b444d66ad16b4d996cc89b34b66d116b4d4d6ca72b42d66cd848d69b45ad3689b362d9b116ab64d5b322d5c9ab6644da6d16d36889ad3665b322d69b32d991366b45b35a88b5b29b32d6916b65366c5ad889b35a2d9ab5110d96c9b16cb993626b532e591b2d9362e716cd89b1356a65b2d93620
  decide +kernel

theorem part_lllrrrlrlrllrl : start.l.l.l.r.r.r.l.r.l.r.l.l.r.l.ok := by
  apply Work.checked _ 0x1b638f1e0e747383b1b3639b0d9b1b36078d9b1acd6c036cd86d9b074dc71b30ec6d8dc366c6cd803738e760e706cd8db0e5c9ad1ab506e5d8e1dc3c3c760369b1acd68d5a9ad01b371c738366c6c6cb4d5a0d9ccd8e787306cd8d9b0d9b1ad35a01cf835ce26f1e1d8763c0399d3a3589ce3b1d8763b0738b64763b435a07334e5a64d9b1cbb0d933b172600d9d3a1b61e366d8366e073a370d9ce0f1cd8da6c1cd9b01ce35cc6b4d1e2ec783c5e26b40e9d1cd3731b340e6d3c66c1b3366c366c6b4d81b9ad835b1ab59a03e2ec760f31e87b0f01cd8d5a9ad1ab535681de3878b9d80d9ad35a35a6b406cec78731f0ec39d8780d9b1b361ab935a3c5e26b4439cb63b1e1cc1ad8db0d69ad1ad36200
  decide +kernel

theorem part_lllrrrlrlrllrr : start.l.l.l.r.r.r.l.r.l.r.l.l.r.r.ok := by
  apply Work.checked _ 0x1b38e70d9ce1cd8366c6d8db06ce70d9cd80d9cec399cc39b06cf4c761b3b0763a371c06d8e3974ee074eb439721ba3a5c839b478e398ee1a78e0e5e63b81d68eb0e5c806cdc4d9b3b0e0f89b35a4738de63b81ad39c4737200f178c6b5a38d9b87381ce6763b073b0dd80f93e18371bb0f163999d8cf181cec71b1d8ec36035cec3986e6687368dc71dc34ec61d638d9cb40dc6ec3c663c71ccd800
  decide +kernel

theorem part_lllrrrlrlrllr : start.l.l.l.r.r.r.l.r.l.r.l.l.r.ok :=
  Work.join start.l.l.l.r.r.r.l.r.l.r.l.l.r (by decide +kernel) part_lllrrrlrlrllrl part_lllrrrlrlrllrr

theorem part_lllrrrlrlrll : start.l.l.l.r.r.r.l.r.l.r.l.l.ok :=
  Work.join start.l.l.l.r.r.r.l.r.l.r.l.l (by decide +kernel) part_lllrrrlrlrlll part_lllrrrlrlrllr

theorem part_lllrrrlrlrlrl : start.l.l.l.r.r.r.l.r.l.r.l.r.l.ok := by
  apply Work.checked _ 0x6b4d68d69ad0e66c2d69ad1ad35a1b36366c1369b1b4d86c5b32d9b136235a6b46b4d686cd16b4d68d69ad0d9c73826d36369b0d2d9b16cd89b10da9c6d4e0
  decide +kernel

theorem part_lllrrrlrlrlrr : start.l.l.l.r.r.r.l.r.l.r.l.r.r.ok := by
  apply Work.checked _ 0x1d8e371b4db06cdc0e6c78738db1b60d9ce80e71bb0d8e59cb41b3c66e1d8f0d81ad8d9b0e66b98d90d9b61b36366c07368f19c9dc33c47638e63ce1a770e0371bb0e58e59e3390366c78cec783969b0ee1e1d8ec1d8bb135a06d8d6c35cc6cc78bb1e0d69b0036d8e1b36c706e72f183b0dc6b4d9b0736d0367638de0ec761b06da72ec6073a366c72ce5a0d9b36366c00d9b86d8d8739c3987635c6cd8371b60ec6b3668d99b3078da6b40739ad8369ad90db873839d35b06b64d6c86dd0e60f4de30786cd9b1b660e74d6c06b63665ce36235b1ab9998369ad46cda01b370dc37360e746c6ce741cd8e0e66d1b8e61e3391cdad0d9b643699ad839b686d35b21b63600
  decide +kernel

theorem part_lllrrrlrlrlr : start.l.l.l.r.r.r.l.r.l.r.l.r.ok :=
  Work.join start.l.l.l.r.r.r.l.r.l.r.l.r (by decide +kernel) part_lllrrrlrlrlrl part_lllrrrlrlrlrr

theorem part_lllrrrlrlrl : start.l.l.l.r.r.r.l.r.l.r.l.ok :=
  Work.join start.l.l.l.r.r.r.l.r.l.r.l (by decide +kernel) part_lllrrrlrlrll part_lllrrrlrlrlr

theorem part_lllrrrlrlrrl : start.l.l.l.r.r.r.l.r.l.r.r.l.ok := by
  apply Work.checked _ 0x739738f0738d9b1b3603cbb63c0399b39c36c1b63b0d9b1b39c06ce70db0ecd87337036731b39c1d9b0ecd806e63c5cd8f0399b8e636e073639c399b86ce600d9ac6b35a1b36366b416cd6369ad0d9ac6d35a09ad356a356a6ad50d69ad1ad4d682d696b35a26b4b59ad111b4d68d9b4366c6cd82d69ab46d35686d35a369ad04d6a6ad51ad4d5aa1b4d68da6b416b4e5a2d69ad135a6b45b4da221b36366c366c6cd82d9b1b4d686cd9b04d9b46d3686ce36705b2d9b135a2366c6cd86cd8d9c16d35a369ad0d9b1b4d826d368da6c399b0b66c5b3626b440
  decide +kernel

theorem part_lllrrrlrlrrr : start.l.l.l.r.r.r.l.r.l.r.r.r.ok := by
  apply Work.checked _ 0x73cc35d8e1ce336c703ce83c66cd8dc1b638d9b1b3981b39b439b0e6cd83a71b631b39d0766d0ec074d6d8e0f1736386d8e366c73600d9b1b361b36366c16cda366d0d9b46cda09b368d9b4366c6ce0b5a6b46b4d686cd8d9b046cd8d9b0d9b1ce0b66d1b3686cda366c1366d1b3686ce3616b4d68d69ad0d9b1b36086ccad66c64d5aca356b29ab540
  decide +kernel

theorem part_lllrrrlrlrr : start.l.l.l.r.r.r.l.r.l.r.r.ok :=
  Work.join start.l.l.l.r.r.r.l.r.l.r.r (by decide +kernel) part_lllrrrlrlrrl part_lllrrrlrlrrr

theorem part_lllrrrlrlr : start.l.l.l.r.r.r.l.r.l.r.ok :=
  Work.join start.l.l.l.r.r.r.l.r.l.r (by decide +kernel) part_lllrrrlrlrl part_lllrrrlrlrr

theorem part_lllrrrlrl : start.l.l.l.r.r.r.l.r.l.ok :=
  Work.join start.l.l.l.r.r.r.l.r.l (by decide +kernel) part_lllrrrlrll part_lllrrrlrlr
