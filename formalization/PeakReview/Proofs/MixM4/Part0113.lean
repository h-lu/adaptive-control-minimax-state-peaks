module

public import PeakReview.Proofs.MixM4.Part0112

/-! Mixed root 4, leaves 2218934 through 2238702 of the proposed subdivision.
The unsigned trace checks both children even if an earlier guard could have closed their parent. -/

@[expose] public section

namespace StatePeaks.Proof.Mesh.Fast.M4

set_option maxHeartbeats 40000000
set_option maxRecDepth 32768

theorem part_lrrrlrlrrrlrrlrr : start.l.r.r.r.l.r.l.r.r.r.l.r.r.l.r.r.ok := by
  apply Work.checked _ 0x6ccd366639b334366c6b61b36361b9c366c6cd80d9b361b3366c1e3666cd80d65b1acd9c35a1ab359a0d56cb1ab951b2cd96cc686cb90eb1c766c6d83d81e3b0dd06b635730dae60dac7581b334d36669ac8d6c6c66cd8db0d90d99b8d86b1b336c6c365b30356b931ab540da5a73366c366c6d06cd6c746b6381b3635b0d9b1b436ce1b36366c0e96c73366c366c6b601acd6c718eb0e566cd8d6369875a581ab54d9355b2b1ab950e5c9b2e41d35b1b60eb60ec6d8d8766c0ecd8d9b07cc1d366c6cd83ad6c0366c6ce1d8d9b06cd8d98d6c6cd81b36366c6c39b6360db1b61b6361d8da6c036c716d8d8e46ab66c61b3636c3366c6cd86d8e0d6c6c66cd8db0c1ad4d68d56d8cc6ad500
  decide +kernel

theorem part_lrrrlrlrrrlrrlr : start.l.r.r.r.l.r.l.r.r.r.l.r.r.l.r.ok :=
  Work.join start.l.r.r.r.l.r.l.r.r.r.l.r.r.l.r (by decide +kernel) part_lrrrlrlrrrlrrlrl part_lrrrlrlrrrlrrlrr

theorem part_lrrrlrlrrrlrrl : start.l.r.r.r.l.r.l.r.r.r.l.r.r.l.ok :=
  Work.join start.l.r.r.r.l.r.l.r.r.r.l.r.r.l (by decide +kernel) part_lrrrlrlrrrlrrll part_lrrrlrlrrrlrrlr

theorem part_lrrrlrlrrrlrrr : start.l.r.r.r.l.r.l.r.r.r.l.r.r.r.ok := by
  apply Work.checked _ 0x76667563b83a983dd143b3639d9c1e1e4ed83c075e33d8635b00eb991d9ce3783981cf8a0d66766c3b0cdd68473c3c6b61f074c6cda26b58f360f34e479c0eb3586cd9ac01d3d1e868e9d68e398d9b440
  decide +kernel

theorem part_lrrrlrlrrrlrr : start.l.r.r.r.l.r.l.r.r.r.l.r.r.ok :=
  Work.join start.l.r.r.r.l.r.l.r.r.r.l.r.r (by decide +kernel) part_lrrrlrlrrrlrrl part_lrrrlrlrrrlrrr

theorem part_lrrrlrlrrrlr : start.l.r.r.r.l.r.l.r.r.r.l.r.ok :=
  Work.join start.l.r.r.r.l.r.l.r.r.r.l.r (by decide +kernel) part_lrrrlrlrrrlrl part_lrrrlrlrrrlrr

theorem part_lrrrlrlrrrl : start.l.r.r.r.l.r.l.r.r.r.l.ok :=
  Work.join start.l.r.r.r.l.r.l.r.r.r.l (by decide +kernel) part_lrrrlrlrrrll part_lrrrlrlrrrlr

theorem part_lrrrlrlrrrrl : start.l.r.r.r.l.r.l.r.r.r.r.l.ok := by
  apply Work.checked _ 0x6e746633666b66c3b30d9b1b361ad9b03a66d98e81dc9837463d3274e68ea7660e74359ab446f1e1ce874c399cc766c3a6cc1ce3b1d81acd63669b1b36343566b4d601b935b3839d43a63a73347671c84e67361b38e61b6635b36360798d6ce0dd074ecc366c6ce1b3639b036cd8d9b0d9b1b3603a6ce361d9b1b1b63801d3ac36369d44e999d3a8836d5b2713c56ccd8d9b0d9b1b31b360ea6d99ac0d96cd8750363b260
  decide +kernel

theorem part_lrrrlrlrrrrrll : start.l.r.r.r.l.r.l.r.r.r.r.r.l.l.ok := by
  apply Work.checked _ 0x74bd2ece18dc8638d6cd8db071b38d9b360e8766336cd8db061cd9b1b360eccdb03c9b36366c1d9b1b3603b36361db07366c6b60eccdb006e5d98c6e906cd8dc3636cd83b4d875b03666cd8d9b0746cd8dc36cd836ce03cc73366c367307671b361b36701d9c399b361b360ece366c366ce01d399b361b360eb368d9ac0ecc6cd9b0d9b07671b361b3670035ada6c33666d870ecc66b69b0c072f3134d99b1b61b36366c39c1b4db336606ccd366c3a0ea36cd8db066ccd9b1b360e1d2db3636861cd9b361b360eccd9b03c9b3670d9b0759b46cd60366c6cd876366c1b66c6d81d366cd86cd83b3366c01b976631b900
  decide +kernel

theorem part_lrrrlrlrrrrrlrlll : start.l.r.r.r.l.r.l.r.r.r.r.r.l.r.l.l.l.ok := by
  apply Work.checked _ 0x1b33ad9b07a1d9c6cd83d9c076633d18366c6cd86b6361b9c6c36731b3606cd8d9b0e366738e706cd8db01b66c366c6d0e73398d9b03666cd86b6361d98d9b1b3601b36366c339c738738e706cd8366c6c673398d9b0e0d9b1b361c738d8e71cc366c6c1b36366c3399b1b361b3600e9e4e71ce1cce60ecd8d9b0d9b1b3603b8e1cce70d9cc1d9b1b361b36366c03b36366c1d99ce36701e4d9b1b360f38d8e71ce00d9b1b1b36366c1b38d9c366c1d98d9b1b361b36366c06cd8d9b0d9b1b360e67386c36cd8d6c1b36366c3671b3601ad9b1b8366c6cd873367039b36366c366c6cd80d99b36366c1ce39c366c1e6366c6cd86cd8d9b000
  decide +kernel

theorem part_lrrrlrlrrrrrlrllr : start.l.r.r.r.l.r.l.r.r.r.r.r.l.r.l.l.r.ok := by
  apply Work.checked _ 0x1ae7b06e8748d6cc6cd8d61d39c7386ce06ccd9b0d9b1b0ee386cd8d9b01d3663b1b360f3346e71b01b34d366c636c66c7331b36366c371b03669a6ccd8e66036cd8e6c3b1c399b363660e9b36366c1d6c6c6ccd9b00d99b386cd8e6c1d98d6cd8d80d6cc6b6363986cccd9b1b360db1b61b4db01b66c6c6cc3ac6cd8d9b0da6cd8076636c71cc3b3636366c00
  decide +kernel

theorem part_lrrrlrlrrrrrlrll : start.l.r.r.r.l.r.l.r.r.r.r.r.l.r.l.l.ok :=
  Work.join start.l.r.r.r.l.r.l.r.r.r.r.r.l.r.l.l (by decide +kernel) part_lrrrlrlrrrrrlrlll part_lrrrlrlrrrrrlrllr

theorem part_lrrrlrlrrrrrlrlrll : start.l.r.r.r.l.r.l.r.r.r.r.r.l.r.l.r.l.l.ok := by
  apply Work.checked _ 0x1ce35b0d9b1b835c6d1b8d8366d361b5839b1ce1ad9b60738d9c371c7381b35a6d0d9b4d80d966cd872cd9b06d3686b63639c6c365a6e36836c6d03b319adad8386d36371b4369b1b360766366c6cd86cd8d9b03b36366c366c6cd80db36361b36366c3666cd81d9b1b361b36366c01b3635b60d9b1b38d83966cd86ad9b0366c6c6c7661b63636cdb01b4da35b1b0d966d3600
  decide +kernel

theorem part_lrrrlrlrrrrrlrlrlr : start.l.r.r.r.l.r.l.r.r.r.r.r.l.r.l.r.l.r.ok := by
  apply Work.checked _ 0x6cd8e70db36360e71b86ccdb0369b1ad8da1b35b1b40d7370746e38e70ee381ad36359b1b360d9b1b3635b00d9b1b361b4d8d9b06b658da8738d8d9b61b0d9c6d8738dc0d9ad8d86ce580f26cd8d9b0d99b360766c6cd86cd8d9b01db1c366c6cd86ce366c0ecd8d9b0d9b1b3601d3671b387339c0ecd8da366c6cd80ecc6ce3670e67381d9b1b361b36366c01b3363a366d86c7670366c6d361b36366c0db363467336c386cd8d8d9c6b0d6c6b46cd8da00
  decide +kernel

theorem part_lrrrlrlrrrrrlrlrl : start.l.r.r.r.l.r.l.r.r.r.r.r.l.r.l.r.l.ok :=
  Work.join start.l.r.r.r.l.r.l.r.r.r.r.r.l.r.l.r.l (by decide +kernel) part_lrrrlrlrrrrrlrlrll part_lrrrlrlrrrrrlrlrlr

theorem part_lrrrlrlrrrrrlrlrr : start.l.r.r.r.l.r.l.r.r.r.r.r.l.r.l.r.r.ok := by
  apply Work.checked _ 0x1af4676ce0c74bb860e3a59b1d9b1dd06cb96c0eb66c19d99ad83e601e60
  decide +kernel

theorem part_lrrrlrlrrrrrlrlr : start.l.r.r.r.l.r.l.r.r.r.r.r.l.r.l.r.ok :=
  Work.join start.l.r.r.r.l.r.l.r.r.r.r.r.l.r.l.r (by decide +kernel) part_lrrrlrlrrrrrlrlrl part_lrrrlrlrrrrrlrlrr

theorem part_lrrrlrlrrrrrlrl : start.l.r.r.r.l.r.l.r.r.r.r.r.l.r.l.ok :=
  Work.join start.l.r.r.r.l.r.l.r.r.r.r.r.l.r.l (by decide +kernel) part_lrrrlrlrrrrrlrll part_lrrrlrlrrrrrlrlr

theorem part_lrrrlrlrrrrrlrrl : start.l.r.r.r.l.r.l.r.r.r.r.r.l.r.r.l.ok := by
  apply Work.checked _ 0x1d2ecc6363b361e5b360766c3b38d9b01adc63b23666d86d9b00dd933ce361c360d6e361e46cd8d8db36074cdb347074d9b1b360f336366c0ecc6cd8d9b0799ce1b3603b361e5b360766c3b36366c01b3396cd8e707986cd8d9b360db8d81d98cdb8d8700
  decide +kernel

theorem part_lrrrlrlrrrrrlrrr : start.l.r.r.r.l.r.l.r.r.r.r.r.l.r.r.r.ok := by
  apply Work.checked _ 0x766c3b66c0ed361d99b36035b8d8746ce366e0db380f25b36366c366cd86cd81b9b1b0e366c6cd86cd8d9b01cd9b1b360f38d8e71ce03b26cd8d9b079c738738e7003976631c6cd8d8d9b360db38366c6cd87386b66c6d80d6cd8e7071b8e366c6cd836cc035d98ce5cc70de4874d9b0ecd8d6c0ec6cc735a6c0ecd875b3607670eb360366c6c7335b0d9b072b3671b61b3606b63663b31ad360d9b1b1ad9b0d9b006d738d871b3366c7383a1d2ecc61cd9b1b60eccd6c0ec6b6361d9b1b60366c6e1cd9b06b66c6c1cd9b1b360eccd9b000
  decide +kernel

theorem part_lrrrlrlrrrrrlrr : start.l.r.r.r.l.r.l.r.r.r.r.r.l.r.r.ok :=
  Work.join start.l.r.r.r.l.r.l.r.r.r.r.r.l.r.r (by decide +kernel) part_lrrrlrlrrrrrlrrl part_lrrrlrlrrrrrlrrr

theorem part_lrrrlrlrrrrrlr : start.l.r.r.r.l.r.l.r.r.r.r.r.l.r.ok :=
  Work.join start.l.r.r.r.l.r.l.r.r.r.r.r.l.r (by decide +kernel) part_lrrrlrlrrrrrlrl part_lrrrlrlrrrrrlrr

theorem part_lrrrlrlrrrrrl : start.l.r.r.r.l.r.l.r.r.r.r.r.l.ok :=
  Work.join start.l.r.r.r.l.r.l.r.r.r.r.r.l (by decide +kernel) part_lrrrlrlrrrrrll part_lrrrlrlrrrrrlr

theorem part_lrrrlrlrrrrrr : start.l.r.r.r.l.r.l.r.r.r.r.r.r.ok := by
  apply Work.checked _ 0x1aecc6336ccd1d99cc1ab0f4a35b8d8746ccd9b1b83b3074bb31874d9b1b360f38d8e71ce03b31b36366c1d9c738738e700ecd1d73075a6c3b38d9b006b6cd8da19b3366c6cd83874bb8e180e5ae4d9b83a798398750e5d66cd83ba0e61b8ce636668ecc6cd8d8d98399b1b361b3636872d9b1b360e71ce1cce700d69ad86ccd9b073b30d9c69b3639c03999b361ac6ccd39b1b0d96e306cd336669b301cdb36361d96c1e4d9c6cd86ce60ecd8db0d9b3601b3634d9b1ce0db26b366c06ccd366c6c3666736360e9d86cd8d366c6e035a6ce346d9b1a01b69b5853b3364da2835cbb386393a7986d35b3606ccd3683a8d60
  decide +kernel

theorem part_lrrrlrlrrrrr : start.l.r.r.r.l.r.l.r.r.r.r.r.ok :=
  Work.join start.l.r.r.r.l.r.l.r.r.r.r.r (by decide +kernel) part_lrrrlrlrrrrrl part_lrrrlrlrrrrrr

theorem part_lrrrlrlrrrr : start.l.r.r.r.l.r.l.r.r.r.r.ok :=
  Work.join start.l.r.r.r.l.r.l.r.r.r.r (by decide +kernel) part_lrrrlrlrrrrl part_lrrrlrlrrrrr

theorem part_lrrrlrlrrr : start.l.r.r.r.l.r.l.r.r.r.ok :=
  Work.join start.l.r.r.r.l.r.l.r.r.r (by decide +kernel) part_lrrrlrlrrrl part_lrrrlrlrrrr

theorem part_lrrrlrlrr : start.l.r.r.r.l.r.l.r.r.ok :=
  Work.join start.l.r.r.r.l.r.l.r.r (by decide +kernel) part_lrrrlrlrrl part_lrrrlrlrrr

theorem part_lrrrlrlr : start.l.r.r.r.l.r.l.r.ok :=
  Work.join start.l.r.r.r.l.r.l.r (by decide +kernel) part_lrrrlrlrl part_lrrrlrlrr

theorem part_lrrrlrl : start.l.r.r.r.l.r.l.ok :=
  Work.join start.l.r.r.r.l.r.l (by decide +kernel) part_lrrrlrll part_lrrrlrlr

theorem part_lrrrlrrllll : start.l.r.r.r.l.r.r.l.l.l.l.ok := by
  apply Work.checked _ 0x1ad335a4b65ac92b96c9694
  decide +kernel

theorem part_lrrrlrrlllrlll : start.l.r.r.r.l.r.r.l.l.l.r.l.l.l.ok := by
  apply Work.checked _ 0x1b336362d9b1c6cd84d568d56ca5366c66cd85ab6626b1b2ad9522
  decide +kernel

theorem part_lrrrlrrlllrllrl : start.l.r.r.r.l.r.r.l.l.l.r.l.l.r.l.ok := by
  apply Work.checked _ 0x1
  decide +kernel

theorem part_lrrrlrrlllrllrrl : start.l.r.r.r.l.r.r.l.l.l.r.l.l.r.r.l.ok := by
  apply Work.checked _ 0x6cd8d64d9b1acd82d99a6c9b2d9366c1366c6c96ad92359b1b25b363649366c6b361b36366c16ad4d9b0d69b3609b36366c366c6cd82d66cd86ad9b046b358d59ab0d66b1acd582d9b1b3586cd8d9ac1366c6c6ab3616cd8d8d66c20
  decide +kernel

theorem part_lrrrlrrlllrllrrr : start.l.r.r.r.l.r.r.l.l.l.r.l.l.r.r.r.ok := by
  apply Work.checked _ 0x1b2b5363a569355a6c764f30ad9356a0b66c6ac9b3636569ab04d9b1a96cd8d923666cd856b649ab46cad529d2b4d58d5a453566c74e2b64d95a86cd8d96a5ab216cd8d566c366c6acd826cd8d65b0d9b1acb42d9b1b361b36366c11ad9b0db360ae9d13a7456c8d9b1b1b36361b3366c359b3605b4cd8d6cc28ecc76615d3274e8ad91b3636366c6c359b361b366c0b666c6ccd86d9b0ecd81439c569b2b46d636b42d935a5686cacd5636c7616a763b0ad40b56a72d26ab51ad35b0e9d0ad946acd8d8dd15b26ac10
  decide +kernel

theorem part_lrrrlrrlllrllrr : start.l.r.r.r.l.r.r.l.l.l.r.l.l.r.r.ok :=
  Work.join start.l.r.r.r.l.r.r.l.l.l.r.l.l.r.r (by decide +kernel) part_lrrrlrrlllrllrrl part_lrrrlrrlllrllrrr

theorem part_lrrrlrrlllrllr : start.l.r.r.r.l.r.r.l.l.l.r.l.l.r.ok :=
  Work.join start.l.r.r.r.l.r.r.l.l.l.r.l.l.r (by decide +kernel) part_lrrrlrrlllrllrl part_lrrrlrrlllrllrr

theorem part_lrrrlrrlllrll : start.l.r.r.r.l.r.r.l.l.l.r.l.l.ok :=
  Work.join start.l.r.r.r.l.r.r.l.l.l.r.l.l (by decide +kernel) part_lrrrlrrlllrlll part_lrrrlrrlllrllr

theorem part_lrrrlrrlllrlr : start.l.r.r.r.l.r.r.l.l.l.r.l.r.ok := by
  apply Work.checked _ 0x6cd8d8d9b0b6719b361366c6c6cd8d9b05acd9b1b3608d6c9b6174ec88d9b1a9b36359685b36364d9b1b3609b38d2d96c90b996cd85ad926b366c6ce0bacd11bc8b51b36364d9b1b360b666c9b34d9b04d96c96b5213666cd8d9b05ad9b1b09acd99b30bb3446b6668bac4ecc5d21b36366c35a6c2d9b1b361b36366c1366c6cd86cd85b363670d9b1b3608d9b1b361b316ce34d9b1b09b3398d9b0b666cd8d9b0416b671a2e93ac5a3a59ac366c6cd86cd8d9b05acd366c6cd826cd8e6366c6cd82d66b4d6847334d9b1b0b5b34d44d66cd8d9b05d66882365b26c6b4b6926cb64d5a35b1ad85d8ec26d2d05b2cce9693566a74ec2e94d608
  decide +kernel

theorem part_lrrrlrrlllrl : start.l.r.r.r.l.r.r.l.l.l.r.l.ok :=
  Work.join start.l.r.r.r.l.r.r.l.l.l.r.l (by decide +kernel) part_lrrrlrrlllrll part_lrrrlrrlllrlr

theorem part_lrrrlrrlllrrll : start.l.r.r.r.l.r.r.l.l.l.r.r.l.l.ok := by
  apply Work.checked _ 0x1b33656366c6c72c2d572a365572a5366c6c6b16cd8d8d9b09aad1aad94a2
  decide +kernel

theorem part_lrrrlrrlllrrlrl : start.l.r.r.r.l.r.r.l.l.l.r.r.l.r.l.ok := by
  apply Work.checked _ 0x1
  decide +kernel

theorem part_lrrrlrrlllrrlrrll : start.l.r.r.r.l.r.r.l.l.l.r.r.l.r.r.l.l.ok := by
  apply Work.checked _ 0x1aad4d63c9e456c9b2b650d5a9b1d3a2d92d95aa0b6c6d86cad9355a86cdb0d95a6ad41366c6cad4d86cd8d5a5ac16d8db0d59b0d9b1acd823666cd873366c15b66c36ce09d93b30ae9d11b3636c366c6c366c6cd86cd8d9b03636c71b61acb66c146b66c35b360aecc76613b31e615cc8d9b1b1b36361b36366c366c6cd81c6cd8db0d9b1b0d99b361ccd9b0286d9b0ece0ae9d139d15b2366c6cd86cd8d9b05accd9b0d99b360c6b2d9c2b5b243b31d9856c9b2b646cd8d9b0d9b1b360b66cd86b66c1399b361cb66c15d98ecc205d2b53a5728d95aa365a72d86d936cc15cb48d5a9ab51ab1b93b30add1356a08
  decide +kernel

theorem part_lrrrlrrlllrrlrrlr : start.l.r.r.r.l.r.r.l.l.l.r.r.l.r.r.l.r.ok := by
  apply Work.checked _ 0x1b2b65363725693656a9ab46d98ecc2ba744e56a0b56c6c6ad26b636c3a7456c9ab504d9b1ac96cd8d92366c71b3615b2d9c26ad1b2b65326cb662b6c93568d956ca914
  decide +kernel

theorem part_lrrrlrrlllrrlrrl : start.l.r.r.r.l.r.r.l.l.l.r.r.l.r.r.l.ok :=
  Work.join start.l.r.r.r.l.r.r.l.l.l.r.r.l.r.r.l (by decide +kernel) part_lrrrlrrlllrrlrrll part_lrrrlrrlllrrlrrlr

theorem part_lrrrlrrlllrrlrrr : start.l.r.r.r.l.r.r.l.l.l.r.r.l.r.r.r.ok := by
  apply Work.checked _ 0x6cad94d5a3654d95b29b2b54738e70ad7243656b49b1b2b926cad94d5a3731b985793c89d2b502d5a6c6b4a6cd8d591366d15ad26b4a6ae62b65b313568d5ca514d56ca6ab51b362b65b246ad4b56a366c56cd8a1b2b53563b1d8574e26cad94355a9ac738ad93656ca05ab4d8d96c96b23596c6cd8ad5a4366c6cad5361b363656a6ac09ce39c2b65b89369b61b4db05b368a3673856ce629b636c36c6d82db1b61b636c1436c6d856e70dce09b4db0ae9d11ccdc39c6c39c6ce1ce366c0e399b173367091b636c2b6c7613b1d8574e88d9b1b361ce366c39c6cd819b370d9b0e66cd873366c0a0b5725cec29b2d926cda366d82b6c51d2b53ac574a3656a8e5a73361ae4db3815d2d210
  decide +kernel

theorem part_lrrrlrrlllrrlrr : start.l.r.r.r.l.r.r.l.l.l.r.r.l.r.r.ok :=
  Work.join start.l.r.r.r.l.r.r.l.l.l.r.r.l.r.r (by decide +kernel) part_lrrrlrrlllrrlrrl part_lrrrlrrlllrrlrrr

theorem part_lrrrlrrlllrrlr : start.l.r.r.r.l.r.r.l.l.l.r.r.l.r.ok :=
  Work.join start.l.r.r.r.l.r.r.l.l.l.r.r.l.r (by decide +kernel) part_lrrrlrrlllrrlrl part_lrrrlrrlllrrlrr

theorem part_lrrrlrrlllrrl : start.l.r.r.r.l.r.r.l.l.l.r.r.l.ok :=
  Work.join start.l.r.r.r.l.r.r.l.l.l.r.r.l (by decide +kernel) part_lrrrlrrlllrrll part_lrrrlrrlllrrlr

theorem part_lrrrlrrlllrrrl : start.l.r.r.r.l.r.r.l.l.l.r.r.r.l.ok := by
  apply Work.checked _ 0x6b4db0b9d135a36696b4936c6d85d3a26cb646cd8d9b0dc6c6cd82d96c5ad20dd16c9ac6b4b5a49d38b64d96a366c6cd85ad98db09ad2e902
  decide +kernel

theorem part_lrrrlrrlllrrrrl : start.l.r.r.r.l.r.r.l.l.l.r.r.r.r.l.ok := by
  apply Work.checked _ 0x1b36366c366c2d9b1b1b36366c13666cc6cd85b36363666cd82366c6c6cd85acd9b1b3826cd366c2d9b33610d69b31b2b653596b21b36366c3569ac9b3605ad363656ca6cae50d9b1b361acb64d6826cd98e5a68d9b1b361b330b66c6ad4d86cd8d9b0d9b04366c6c6cd8d9b05acd9b1b3826cd3666cd82d6cd8d846cd9b1b0bb3135b336175886cd8d9b0d65b26b42d9b1b361b36366c1366c6cd872d3616cd8d9b0d9b1b3608d9b1b361b316cd8d8d9b1b609b36366c366c2d9c69b36366c102
  decide +kernel

theorem part_lrrrlrrlllrrrrr : start.l.r.r.r.l.r.r.l.l.l.r.r.r.r.r.ok := by
  apply Work.checked _ 0x6cd8d8e58b66c6c6cd84d9b1b361acd85b363670d9b1b3608d969b38d85cb64d6cd823596c6b4a6b2d366c56b486cd8d5a4d9b1b2d2d905b352d9b1a4366c6c6cd85b38cd9b09b36398d9b1b360b666cd8d9b046b64d6cd82e9d911b363564d9b1ab4b90b66c6c9b363566c1366c696cb6482
  decide +kernel

theorem part_lrrrlrrlllrrrr : start.l.r.r.r.l.r.r.l.l.l.r.r.r.r.ok :=
  Work.join start.l.r.r.r.l.r.r.l.l.l.r.r.r.r (by decide +kernel) part_lrrrlrrlllrrrrl part_lrrrlrrlllrrrrr

theorem part_lrrrlrrlllrrr : start.l.r.r.r.l.r.r.l.l.l.r.r.r.ok :=
  Work.join start.l.r.r.r.l.r.r.l.l.l.r.r.r (by decide +kernel) part_lrrrlrrlllrrrl part_lrrrlrrlllrrrr

theorem part_lrrrlrrlllrr : start.l.r.r.r.l.r.r.l.l.l.r.r.ok :=
  Work.join start.l.r.r.r.l.r.r.l.l.l.r.r (by decide +kernel) part_lrrrlrrlllrrl part_lrrrlrrlllrrr

theorem part_lrrrlrrlllr : start.l.r.r.r.l.r.r.l.l.l.r.ok :=
  Work.join start.l.r.r.r.l.r.r.l.l.l.r (by decide +kernel) part_lrrrlrrlllrl part_lrrrlrrlllrr

theorem part_lrrrlrrlll : start.l.r.r.r.l.r.r.l.l.l.ok :=
  Work.join start.l.r.r.r.l.r.r.l.l.l (by decide +kernel) part_lrrrlrrllll part_lrrrlrrlllr

theorem part_lrrrlrrllrl : start.l.r.r.r.l.r.r.l.l.r.l.ok := by
  apply Work.checked _ 0x6b4e968d68d69ad985bc89ad0d5a99b2d30
  decide +kernel

theorem part_lrrrlrrllrrl : start.l.r.r.r.l.r.r.l.l.r.r.l.ok := by
  apply Work.checked _ 0x6ce34d69ac6cd82d66cd8d84e71a6b358d9b05b3671a235b31749ad98ba436b1749d2e46b4d686cd362d99b3984d9a6c5acd9b08d6c5b526b62eb105ad35a359b0d66ce616e6689ad9a2eb11d4ba4e968274b4e968d69ad0d99b16b66c26ccd8b5b3446b62e936c5d20b59ac6cd86b668ba4dac5d23a5a6b411b36363716c9ac2d9c71ad35a361366c731cb4e5a359ac173335a6b1b360835b31749d62d1acd61acd63670d6cd17589d62e91d2d35a0b59a74b3a58d66a1366c731d2d3a5a35a6b05acd66b1ac2356b34c5ad926b66c68bac40
  decide +kernel

theorem part_lrrrlrrllrrr : start.l.r.r.r.l.r.r.l.l.r.r.r.ok := by
  apply Work.checked _ 0x6cd8cd69c2e65ad24d9b1b1ad35a366c16ccd66c738235b25ad235a5b49ad98bb11b2d91ad366c2d969b3361365a172d3a5a3568d969cb616e4db309ad09b2ad50d5ac9749ae71a2eb11ac6b4d68d68d69b6174ec89ad0b59ac69cf22d4d6135a0
  decide +kernel

theorem part_lrrrlrrllrr : start.l.r.r.r.l.r.r.l.l.r.r.ok :=
  Work.join start.l.r.r.r.l.r.r.l.l.r.r (by decide +kernel) part_lrrrlrrllrrl part_lrrrlrrllrrr

theorem part_lrrrlrrllr : start.l.r.r.r.l.r.r.l.l.r.ok :=
  Work.join start.l.r.r.r.l.r.r.l.l.r (by decide +kernel) part_lrrrlrrllrl part_lrrrlrrllrr

theorem part_lrrrlrrll : start.l.r.r.r.l.r.r.l.l.ok :=
  Work.join start.l.r.r.r.l.r.r.l.l (by decide +kernel) part_lrrrlrrlll part_lrrrlrrllr

theorem part_lrrrlrrlrll : start.l.r.r.r.l.r.r.l.r.l.l.ok := by
  apply Work.checked _ 0x6b538e52d969726b4a2ad5a9b1ad29ab38d5a454
  decide +kernel

theorem part_lrrrlrrlrlrll : start.l.r.r.r.l.r.r.l.r.l.r.l.l.ok := by
  apply Work.checked _ 0x6
  decide +kernel

theorem part_lrrrlrrlrlrlrl : start.l.r.r.r.l.r.r.l.r.l.r.l.r.l.ok := by
  apply Work.checked _ 0x1ccd93671b360b99b26ce366c12e5c95cce4a3671a6ce36453671b361b38d8738d9b0d9c6cd815ccd9c39c6d82e71b38738d9b049b363636c6c366c6cd86cd8d6c0cd9b1b1b1b3636366c14366c71b26d8d9b0d9b056cd8d8d9366c6cd86cd8d831b38d92b66c6c946cd8d92d9b1b249b635b0d9b0db1b61b360ad9b1ad86cd8d9b06cd8d9b0db1b360635b1b46cd86d8da366c15b36366c36c6c366c6cd86cdb028d9b1b361b36396c1b36366c369b0db1b361b4d681c6cd8d8d9b0ad9b1b361ad36180d99b16e38d9c25aad5472b94a9b3636366c2b66c66cd85355a8d955b2a90
  decide +kernel

theorem part_lrrrlrrlrlrlrrl : start.l.r.r.r.l.r.r.l.r.l.r.l.r.r.l.ok := by
  apply Work.checked _ 0x1ae4b5d235a3656b4a4e5d25ae49ad2d686d35cc2b5cc5ae70935a56d2835a6b46c6d2b649ad35a366c36c96d989764aec9472b40
  decide +kernel

theorem part_lrrrlrrlrlrlrrr : start.l.r.r.r.l.r.r.l.r.l.r.l.r.r.r.ok := by
  apply Work.checked _ 0x6b4ad694d9b315b366c28d5b25acb6c50d69b39856b9399b3829b2b5a50d69a72d16cb6589ad36397272e42d99b2d935a11b2da935d21cce4b9c6d8d84b5b19b256b636366c6c28e5c95ad928366cd15b366c29b366c2b66cd851ad62b5b345366cc56b668a1b34e71b82b66c6cd8e705366c73639c15b36366c73828d66e3856cd8e71b0a6cce71b0ad9b1ce39c141ace71b82b6672e4d684d6738d856b9c68a366b4d16d89b662b6c439c7386cd8d9b056cd8e70d9b1b360a738e70d9b1b360ad9b1ce1b36366c14738d8d9b1ad82b666cd8d614e71b1b36366c15b3366c6cd8280
  decide +kernel

theorem part_lrrrlrrlrlrlrr : start.l.r.r.r.l.r.r.l.r.l.r.l.r.r.ok :=
  Work.join start.l.r.r.r.l.r.r.l.r.l.r.l.r.r (by decide +kernel) part_lrrrlrrlrlrlrrl part_lrrrlrrlrlrlrrr

theorem part_lrrrlrrlrlrlr : start.l.r.r.r.l.r.r.l.r.l.r.l.r.ok :=
  Work.join start.l.r.r.r.l.r.r.l.r.l.r.l.r (by decide +kernel) part_lrrrlrrlrlrlrl part_lrrrlrrlrlrlrr

theorem part_lrrrlrrlrlrl : start.l.r.r.r.l.r.r.l.r.l.r.l.ok :=
  Work.join start.l.r.r.r.l.r.r.l.r.l.r.l (by decide +kernel) part_lrrrlrrlrlrll part_lrrrlrrlrlrlr

theorem part_lrrrlrrlrlrr : start.l.r.r.r.l.r.r.l.r.l.r.r.ok := by
  apply Work.checked _ 0x1ad2d96c9365b24db1b615ad23656ca6d8adb146b4b5c91b36c2d9b44b56ca0da6d16b636c26cb93696d21b3635b0b5b36684da6d16cd8d6c219ad8ad6c5366cc56cd98a36c56d8a6d8ad6c50d9b3616cd9b096ccd9b0d9b360a6cd98b66b12d9b3616cd9890365b25ad46b4a6cb64b65b24d973896ad486b4b5c9356a356a935c972e49ad2d7246cda2d9b44b65b240db1b86c6c9a9b635b0da6d839c6e0d69b46ae0d986da370d8d69ae44d6636c6b986d36c1ce39c1ad3671b61b38d83666c6ccd981b4c1b3638d92b69c6b49acc0c
  decide +kernel

theorem part_lrrrlrrlrlr : start.l.r.r.r.l.r.r.l.r.l.r.ok :=
  Work.join start.l.r.r.r.l.r.r.l.r.l.r (by decide +kernel) part_lrrrlrrlrlrl part_lrrrlrrlrlrr

theorem part_lrrrlrrlrl : start.l.r.r.r.l.r.r.l.r.l.ok :=
  Work.join start.l.r.r.r.l.r.r.l.r.l (by decide +kernel) part_lrrrlrrlrll part_lrrrlrrlrlr

theorem part_lrrrlrrlrrl : start.l.r.r.r.l.r.r.l.r.r.l.ok := by
  apply Work.checked _ 0x1b33658b65b24da6c6cb64da16ccda6c235b45b88d69672a6cb4b59366c56ca1acb36535969b2d2d905ad35a235c96c9b3718b5b11b2d91b2d9366c6ad360b65b26ccd69b04d5a0
  decide +kernel

theorem part_lrrrlrrlrrrlll : start.l.r.r.r.l.r.r.l.r.r.r.l.l.l.ok := by
  apply Work.checked _ 0x6b366c2b5ccd1359b3615ad9a23695ca6d2b94366c6c738e70d9b305b36399ce1b609b34d8b666cc4da6c5b336c20e95d274ae91ab4d5a86cd8e6366c2d99b36366c13666c6d85b3366c6cd82359b316b9c626b36c2d6cc40b666cd856b6689b3366c2d6b126d8ae536c5a46d8d8e71b1b60b65b398d84da6c6ccdb05b3366c35b30a1d2ba4e95d23569ab4366c6c5b33666cd826cd8d8b59b39846cd8b6cc4d9b16d9881356a6ad46b61ad34b66d84d5a1b4da366c35d26b91ad05ab5356a359ac35b616b5b09ab4e5a4366c6cd86d8ba4db17235a6b408
  decide +kernel
