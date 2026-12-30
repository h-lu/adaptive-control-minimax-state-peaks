module

public import PeakReview.Proofs.MixM1.Part0022

/-! Mixed root 1, leaves 450929 through 470866 of the proposed subdivision.
The unsigned trace checks both children even if an earlier guard could have closed their parent. -/

@[expose] public section

namespace StatePeaks.Proof.Mesh.Fast.M1

set_option maxHeartbeats 40000000
set_option maxRecDepth 32768

theorem part_llrlrllrrllrrllrlrrlrl : start.l.l.r.l.r.l.l.r.r.l.l.r.r.l.l.r.l.r.r.l.r.l.ok := by
  apply Work.checked _ 0x7938e70cd699b1b4d4d986b35a0e6d1ce98731ad35a23b8d87b6307ce0d75a6d601eb0db33835d686ad9ad301d99b8d839ece0399ec36cce01ab5a27b33583d64399759ab41ab0f586e86f43560e71ea361ce3d1b02f2a7550366731ab6689cce639c35a8c73c36666c39c6b43b1ce1d8e6c0b5366c6cd6a1b3636741ccd9b0e66cd816b668ec20
  decide +kernel

theorem part_llrlrllrrllrrllrlrrlrrl : start.l.l.r.l.r.l.l.r.r.l.l.r.r.l.l.r.l.r.r.l.r.r.l.ok := by
  apply Work.checked _ 0x1b370d9ab0db5473360d9b3706ce60e939b1b36a1b8d7073366c399ae05d323c761b19b66c631e9b361b66c0bb363668d9b1b360476662ead44ecd34d9b1b341756cd3086cb8d8ed8c66d9b1d830d9b1d9b18bb34d9a105b27669b342ead48ecccd9b1a89ea90e59b0d9b51ad9b1b3613b34d9a21ae3ad2740b7510
  decide +kernel

theorem part_llrlrllrrllrrllrlrrlrrr : start.l.l.r.l.r.l.l.r.r.l.l.r.r.l.l.r.l.r.r.l.r.r.r.ok := by
  apply Work.checked _ 0x7786c3d9b183ced0e781aecd8d98d9b3403d661eb306baccd60dc0eccde1b073e6c60738f661b66700d66cd1d0f66c76073b06d9b19b30d5ea06cdb28ead471da8c1ccf66c7606ea0dc7668ec06ad62399e9d073639b0eb4d6681ce3c39c6ce1ce366c1e073639c3b439c7385d8c8e9b61d35b067334e71b0bb1e107e63c0d7666b1b4d680e6770736c370eb580d759b06ac736370ce71cc5cc81d26cdc3b0d98ead9a0d9b398f307a83ad8766c1d6c3b36066ae662d9b1b1b361ab5c366c10db363b066d9b1b3609d9b1b361b36366c0bb34d4d9b1b3420e5d99a6cd35a06eb3356a06cdc3b0d98eb43b1c7316d363b086eb437a0d6cd8ec19ad2d9b1b36102dd10
  decide +kernel

theorem part_llrlrllrrllrrllrlrrlrr : start.l.l.r.l.r.l.l.r.r.l.l.r.r.l.l.r.l.r.r.l.r.r.ok :=
  Work.join start.l.l.r.l.r.l.l.r.r.l.l.r.r.l.l.r.l.r.r.l.r.r (by decide +kernel) part_llrlrllrrllrrllrlrrlrrl part_llrlrllrrllrrllrlrrlrrr

theorem part_llrlrllrrllrrllrlrrlr : start.l.l.r.l.r.l.l.r.r.l.l.r.r.l.l.r.l.r.r.l.r.ok :=
  Work.join start.l.l.r.l.r.l.l.r.r.l.l.r.r.l.l.r.l.r.r.l.r (by decide +kernel) part_llrlrllrrllrrllrlrrlrl part_llrlrllrrllrrllrlrrlrr

theorem part_llrlrllrrllrrllrlrrl : start.l.l.r.l.r.l.l.r.r.l.l.r.r.l.l.r.l.r.r.l.ok :=
  Work.join start.l.l.r.l.r.l.l.r.r.l.l.r.r.l.l.r.l.r.r.l (by decide +kernel) part_llrlrllrrllrrllrlrrll part_llrlrllrrllrrllrlrrlr

theorem part_llrlrllrrllrrllrlrrr : start.l.l.r.l.r.l.l.r.r.l.l.r.r.l.l.r.l.r.r.r.ok := by
  apply Work.checked _ 0x7b0f9836666cd8d0de61bce079c3b8d83ce1f4e01bb0f31d99e406cd399a360dce1f38706cd86ec3783b1ccec1ce7460dd86e1e70fa703c6cf00e90f986f381e638ec706f30ec706d2738e6bb039a6b360ec73d0738da0da46f0d8dc6c3761b1e38d83359cd8dc31b8cd99b3187336335a58d6d2c1cd78359ce370c359b1ad6581835b3634d9b1a873a790ba66c73a39874e81f339c0f43666ccc3746e1e63d83b1ec06e8ec7667601ab668e078e70b59b344e71cc66b3668e0dd86f074e3706e8e7607273c39ac39b1acd83b1cf07339b03902
  decide +kernel

theorem part_llrlrllrrllrrllrlrr : start.l.l.r.l.r.l.l.r.r.l.l.r.r.l.l.r.l.r.r.ok :=
  Work.join start.l.l.r.l.r.l.l.r.r.l.l.r.r.l.l.r.l.r.r (by decide +kernel) part_llrlrllrrllrrllrlrrl part_llrlrllrrllrrllrlrrr

theorem part_llrlrllrrllrrllrlr : start.l.l.r.l.r.l.l.r.r.l.l.r.r.l.l.r.l.r.ok :=
  Work.join start.l.l.r.l.r.l.l.r.r.l.l.r.r.l.l.r.l.r (by decide +kernel) part_llrlrllrrllrrllrlrl part_llrlrllrrllrrllrlrr

theorem part_llrlrllrrllrrllrl : start.l.l.r.l.r.l.l.r.r.l.l.r.r.l.l.r.l.ok :=
  Work.join start.l.l.r.l.r.l.l.r.r.l.l.r.r.l.l.r.l (by decide +kernel) part_llrlrllrrllrrllrll part_llrlrllrrllrrllrlr

theorem part_llrlrllrrllrrllrrl : start.l.l.r.l.r.l.l.r.r.l.l.r.r.l.l.r.r.l.ok := by
  apply Work.checked _ 0x1b36366c37389b1ad360b5a69ccd8d91366c66cd8d16cda688d66cb45d29ad8b439b31b46b4d68738da35a6b416d38d8e64d9b6471b36889b36366c369b1b4d82d9ad1a9d38d9b0e6704732d936717322d96cd3453566cb5175282d6c9c59ab1ab1cb4d4d3569ad2d1b343596cd350b56acc5c8d5e2d35345d274a3a959a13599b34c5d29b52c6ac6cd8cd9b1a8b56cc7513666ccc5d28ea569ac16ae959988
  decide +kernel

theorem part_llrlrllrrllrrllrrrl : start.l.l.r.l.r.l.l.r.r.l.l.r.r.l.l.r.r.r.l.ok := by
  apply Work.checked _ 0x6b9c35b382d9b1b361b36366c135b1b985b38d63671b3608d9b1b346cd8d9b05b34cd9b1c27334e66c2d5acc435b386e705b36369b0d9b1b93609b98f30b66c6cd86cd8d9b046cd8d9b0d9b1b360b66c6b586e36366cd04e66cc6ce36616ce3366c6d082d9b1c72cd8da85ab59a9a29ab669a2ba51d4acd46cb636366b34365d2d86b1b3a5c8dc0bb685c78b1ab1d6c6b6702ead5a88eb61790eb59166b058da6d1acc6e71368d969b415ab33c59a9aa28e99a6d2f513968d85ad5989ad98b46e8ad04
  decide +kernel

theorem part_llrlrllrrllrrllrrrrll : start.l.l.r.l.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.l.l.ok := by
  apply Work.checked _ 0x1
  decide +kernel

theorem part_llrlrllrrllrrllrrrrlrll : start.l.l.r.l.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.l.r.l.l.ok := by
  apply Work.checked _ 0x6b5a4e96b66236732d90dac9ba46cd8366ac73398b399cc5a86d4d6b48d9b033ab174756b30b1acd46b8ecce176435c72c16e23ad366cc1756b309db0bc47a8b4d4766cd86d82ecd8d6366cd04f34e9b341755b34d423b33366176a89daa2d05b26b34d3aad9a6a17a47a931ab0b90
  decide +kernel

theorem part_llrlrllrrllrrllrrrrlrlrl : start.l.l.r.l.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.l.r.l.r.l.ok := by
  apply Work.checked _ 0x6d8db0e399b38738d9b0639c66ce399d0c3674738ec19ad4b646b4da0d6c761dc1b38d9b0d9c6cd83b50738ce6761ce367061ce366c39c6cd83366738d85d3a239c74e19ad98b71033cc76707670ecd817669a9b3636682766d682ed487599b34d42f544f5458766c3b360ecd8766c0cecd8d9b0d9b1b36063cd9b0e6cd819d5a9b3366843b363668d9b1b3605d9a69b3635a09d9a69b3636682ed5205c8
  decide +kernel

theorem part_llrlrllrrllrrllrrrrlrlrr : start.l.l.r.l.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.l.r.l.r.r.ok := by
  apply Work.checked _ 0x1e33ae635b30366c7361d666cd8d6039d86ec1e706cd8d9b0d9b1b360ed40d9b1cd8756b3073398b991ad8d9b0d6c6cd83c36673345ce20f98ece0e7607b36366c366cd8078cf3d0366c7361d669b335807b3358d9b0378366c7361d6c1b3398b99035a93671b385cc9b38d9c2d91b4cd9b1b0b9d13666ce36173a21b2d9b13a5ae623a56a6b58db0b641cbb34d4d9b1b340d5c3671b385ad4d9b1a1b638d9c2e990da9ad2d9b11ea8cdb15a818
  decide +kernel

theorem part_llrlrllrrllrrllrrrrlrlr : start.l.l.r.l.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.l.r.l.r.ok :=
  Work.join start.l.l.r.l.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.l.r.l.r (by decide +kernel) part_llrlrllrrllrrllrrrrlrlrl part_llrlrllrrllrrllrrrrlrlrr

theorem part_llrlrllrrllrrllrrrrlrl : start.l.l.r.l.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.l.r.l.ok :=
  Work.join start.l.l.r.l.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.l.r.l (by decide +kernel) part_llrlrllrrllrrllrrrrlrll part_llrlrllrrllrrllrrrrlrlr

theorem part_llrlrllrrllrrllrrrrlrr : start.l.l.r.l.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.l.r.r.ok := by
  apply Work.checked _ 0x1b35b0f0d9b1ccd9c18dc66cd9b08d6c6ce6174b91cd8b836731cec1d6b41b38d9b0d9b1b360f41b370f0d9cc6ce367061ce3670d9b1b360cd5b316c8e71b4d6c19d2d9033a674ec2e4d961b365686ccd9c6c2e71365ccd16c8d7316c9d4b90dd266b5368b64dc581365b626b1b361b68cd66ce13658d9b385c6c178b4d4d53d36c176a89d8b1e8b4d428d9b8b93946b51ba4e365b26e2e4399b3416acbd5166a6a2d1ab33b45a6b46ac2cea50
  decide +kernel

theorem part_llrlrllrrllrrllrrrrlr : start.l.l.r.l.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.l.r.ok :=
  Work.join start.l.l.r.l.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.l.r (by decide +kernel) part_llrlrllrrllrrllrrrrlrl part_llrlrllrrllrrllrrrrlrr

theorem part_llrlrllrrllrrllrrrrl : start.l.l.r.l.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.l.ok :=
  Work.join start.l.l.r.l.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.l (by decide +kernel) part_llrlrllrrllrrllrrrrll part_llrlrllrrllrrllrrrrlr

theorem part_llrlrllrrllrrllrrrrr : start.l.l.r.l.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.r.ok := by
  apply Work.checked _ 0x6ce6c3673835ac376c1b9b0770e6d18f1b21bb360dae703ce1d8f0ed41d8d9b6181c8d9b361b366c16e363726c3761b1b718dc830dd86c78cda1bce0de0ec71b066ccd66cc4d96d88d9ac5c6c359ccd9c39c6cd831ce3359b311b3398ba58d6c09b36366c366c6e4d82d66c6cd86cb8d6371b0439ce1b9c1b33661bb360de703cd8733b4db01dc3731e1e0379b606f381d9ac3ec703ce1ccee8035ac46b66c35cd8368db61b1ce9d18db21bb0dc3b1b63b0c6e718186f383760ee1c738379b06ec1e70e3b1c0ce73639c3c1ccce719ce366c186cf0cd963a678c6752c1cd7439cd8e6c30d669cce335a5818d9b1b361b8d8d9b41738b667331365b0d6c73839c673339c631b2d86ad6a58e6c082
  decide +kernel

theorem part_llrlrllrrllrrllrrrr : start.l.l.r.l.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.ok :=
  Work.join start.l.l.r.l.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r (by decide +kernel) part_llrlrllrrllrrllrrrrl part_llrlrllrrllrrllrrrrr

theorem part_llrlrllrrllrrllrrr : start.l.l.r.l.r.l.l.r.r.l.l.r.r.l.l.r.r.r.ok :=
  Work.join start.l.l.r.l.r.l.l.r.r.l.l.r.r.l.l.r.r.r (by decide +kernel) part_llrlrllrrllrrllrrrl part_llrlrllrrllrrllrrrr

theorem part_llrlrllrrllrrllrr : start.l.l.r.l.r.l.l.r.r.l.l.r.r.l.l.r.r.ok :=
  Work.join start.l.l.r.l.r.l.l.r.r.l.l.r.r.l.l.r.r (by decide +kernel) part_llrlrllrrllrrllrrl part_llrlrllrrllrrllrrr

theorem part_llrlrllrrllrrllr : start.l.l.r.l.r.l.l.r.r.l.l.r.r.l.l.r.ok :=
  Work.join start.l.l.r.l.r.l.l.r.r.l.l.r.r.l.l.r (by decide +kernel) part_llrlrllrrllrrllrl part_llrlrllrrllrrllrr

theorem part_llrlrllrrllrrll : start.l.l.r.l.r.l.l.r.r.l.l.r.r.l.l.ok :=
  Work.join start.l.l.r.l.r.l.l.r.r.l.l.r.r.l.l (by decide +kernel) part_llrlrllrrllrrlll part_llrlrllrrllrrllr

theorem part_llrlrllrrllrrlrl : start.l.l.r.l.r.l.l.r.r.l.l.r.r.l.r.l.ok := by
  apply Work.checked _ 0x1
  decide +kernel

theorem part_llrlrllrrllrrlrrl : start.l.l.r.l.r.l.l.r.r.l.l.r.r.l.r.r.l.ok := by
  apply Work.checked _ 0x73b38766cc0e798f33980bb476a1b1d5ac35ad83770f830768ead60e783b34d99a1d9b330768e66b406367386cecd61c16d3636e70dce09bb1e610da6c6f387704de63ce08239c73878e39c16ef073873c18dce39b0e71cd823738e70e709ab66c6cd86cd8d9b043d1e2d686f1c7361ce11b9c64dcd8e6c366c209ce39c39c7382dcd8d9b0e6c6cd82738b99b1ce36611ce370b66c66cd8c4d69b345acd9886e71b361ce366c1365b38d98d9c6cd823996cd8d366c6a26cd39b0b6666ccc410
  decide +kernel

theorem part_llrlrllrrllrrlrrr : start.l.l.r.l.r.l.l.r.r.l.l.r.r.l.r.r.r.ok := by
  apply Work.checked _ 0x74ce70d9d9cc382dc6d1bce1dc13739c39ce0878f0da3d1f0f0da1b73879c104d9ce1b39c16d3636b98d7309ba744369b1b7386e704dd8ec208e71ce1ce39c16e71cd8738e6c13736366c39c6cd82356cd8d9a39b1b3609b8e2d9a69b36358437c38e70e71e3826e71b361ce366c11b9b1cd8738e6c1365b363668d9b1b36082738e6c39c7382f1c5ccd63671b309b2d5b3446cd3668b56c939721b2d9c6cc6ce366c139c5b34e66c239b1cd85b33366626b52d5ac410
  decide +kernel

theorem part_llrlrllrrllrrlrr : start.l.l.r.l.r.l.l.r.r.l.l.r.r.l.r.r.ok :=
  Work.join start.l.l.r.l.r.l.l.r.r.l.l.r.r.l.r.r (by decide +kernel) part_llrlrllrrllrrlrrl part_llrlrllrrllrrlrrr

theorem part_llrlrllrrllrrlr : start.l.l.r.l.r.l.l.r.r.l.l.r.r.l.r.ok :=
  Work.join start.l.l.r.l.r.l.l.r.r.l.l.r.r.l.r (by decide +kernel) part_llrlrllrrllrrlrl part_llrlrllrrllrrlrr

theorem part_llrlrllrrllrrl : start.l.l.r.l.r.l.l.r.r.l.l.r.r.l.ok :=
  Work.join start.l.l.r.l.r.l.l.r.r.l.l.r.r.l (by decide +kernel) part_llrlrllrrllrrll part_llrlrllrrllrrlr

theorem part_llrlrllrrllrrrll : start.l.l.r.l.r.l.l.r.r.l.l.r.r.r.l.l.ok := by
  apply Work.checked _ 0x1
  decide +kernel

theorem part_llrlrllrrllrrrlrll : start.l.l.r.l.r.l.l.r.r.l.l.r.r.r.l.r.l.l.ok := by
  apply Work.checked _ 0x76638ea70cea39c731ce3863acd87591ce398cd9ac366731d21d68d8d9b19aa1d9a3b360e7590eb873605b4d8e71699b34cb0d6c6aad6839b1b598d873366c08
  decide +kernel

theorem part_llrlrllrrllrrrlrlr : start.l.l.r.l.r.l.l.r.r.l.l.r.r.r.l.r.l.r.ok := by
  apply Work.checked _ 0x766c63b3660ecd1d43e0e669ad3360f2b476ce2d9a41d4eac1ce39c1accd59a0ed368da6d0d9b46cda076c6cd86d89cd8e41ad9b1b26cd8d90fc85ccd8e668e71b31ce3601e5a72d0ed8e36623e16cb5365a8738e633669b33441d9b1e0ecd83b3639366c6876c6b46d8d8734e603b361d47969ad0eb4ce6206ad61d9ab46cd86cd86cd8d9b0d9b03b35a3668d9b0d9b1ac6cd80f271ce19acb4e5a3698d69acb46cc359a6ccd60733639b0d699a6b4d4d986ad5a03b3634d98d61d5a8c6cce6357334750e66c727460ece2ec4766c5ad21d9ad1b361b361b336635b03b353668da6c356a6b407953aa63b338d98d9a1d666cc30350
  decide +kernel

theorem part_llrlrllrrllrrrlrl : start.l.l.r.l.r.l.l.r.r.l.l.r.r.r.l.r.l.ok :=
  Work.join start.l.l.r.l.r.l.l.r.r.l.l.r.r.r.l.r.l (by decide +kernel) part_llrlrllrrllrrrlrll part_llrlrllrrllrrrlrlr

theorem part_llrlrllrrllrrrlrrl : start.l.l.r.l.r.l.l.r.r.l.l.r.r.r.l.r.r.l.ok := by
  apply Work.checked _ 0x766c3a3c6c66b586cce30e66cccb543b34d66c1cec876743682d669b362d5a46b4d5a1ce359a366b4139c738734e68738e68746b4d68d9366b46c89ccdcc8da6c39c7358734da0b996c9b368b67111cb4e5c8b699b314d96a738b645ab598a1ce398cd66ac36671d239c738734e68738e686b46b4d68d9366b46c8c36719aa6cb939722db19b31416d8d8d9b0d2d65b3163599b4d68d86ae685d528d6959aa3566cccb1b35a368d9b0db1c2d9a9a6d8d16c86aad6356a56a08
  decide +kernel

theorem part_llrlrllrrllrrrlrrrlll : start.l.l.r.l.r.l.l.r.r.l.l.r.r.r.l.r.r.r.l.l.l.ok := by
  apply Work.checked _ 0x1
  decide +kernel

theorem part_llrlrllrrllrrrlrrrllrl : start.l.l.r.l.r.l.l.r.r.l.l.r.r.r.l.r.r.r.l.l.r.l.ok := by
  apply Work.checked _ 0x1d38e70cd6969ad8b46ac6ad366968d9ad06ccd4d9a6cc0e66c7361ab2d69a9a36b20f8ec3661ecd887b61d9b078ec0f66c6cd1b3601ed23d60f669a9b341b0766673b0d83bb36303bb34873d5806cce9699b0d6a1ecd30dc397599b3506ac36d4763360e676cd30dc1b3b183a90e66731ad64e1ccd8cb1b36366c36d46cd8399b8d86ce60d39c6b86e358738db0db8160
  decide +kernel

theorem part_llrlrllrrllrrrlrrrllrr : start.l.l.r.l.r.l.l.r.r.l.l.r.r.r.l.r.r.r.l.l.r.r.ok := by
  apply Work.checked _ 0x1d99b30f90f68ecd0f1d81ecd3536680f4787ac35e03bc3661dd9a41dd0e7b00d5b4b4e5347543d86c6bad4361b36366ac1ccf561b0d9b360748e6763a3cc76607363c3ad6606e3743b60e71b386cd8d9b0707363c3d0d696369b61b6366c19ad98b641ed8766c1e3b03d9a6b1b3603c6768ea3b61d9a06cd8f0eab669a80f599b341af073639b0ed50d696a07526cec3663399c96a35b4c5b26ad98b6435ad26e91ab4e745c835d56b41b1b3b0d98f4399cc5b21b5365ad23674ad40c39b1b361b6366c1cce6c366c19b4d70d9ac3a6e1b60b1b2cd963a59d2c3699b34366c6b4b35a586cdb2366c0b971e8b1ab1ae3b174359a85b20
  decide +kernel

theorem part_llrlrllrrllrrrlrrrllr : start.l.l.r.l.r.l.l.r.r.l.l.r.r.r.l.r.r.r.l.l.r.ok :=
  Work.join start.l.l.r.l.r.l.l.r.r.l.l.r.r.r.l.r.r.r.l.l.r (by decide +kernel) part_llrlrllrrllrrrlrrrllrl part_llrlrllrrllrrrlrrrllrr

theorem part_llrlrllrrllrrrlrrrll : start.l.l.r.l.r.l.l.r.r.l.l.r.r.r.l.r.r.r.l.l.ok :=
  Work.join start.l.l.r.l.r.l.l.r.r.l.l.r.r.r.l.r.r.r.l.l (by decide +kernel) part_llrlrllrrllrrrlrrrlll part_llrlrllrrllrrrlrrrllr

theorem part_llrlrllrrllrrrlrrrlrl : start.l.l.r.l.r.l.l.r.r.l.l.r.r.r.l.r.r.r.l.r.l.ok := by
  apply Work.checked _ 0x74
  decide +kernel

theorem part_llrlrllrrllrrrlrrrlrrl : start.l.l.r.l.r.l.l.r.r.l.l.r.r.r.l.r.r.r.l.r.r.l.ok := by
  apply Work.checked _ 0x1b59b1b4d86d36369b03e85d38d98e9c70d9d1b346ce8c0f61e86cd8d366c6a1cee383b1d731ae603b8f0766c1d9cc3f180de707670eccd9b00d9a6a6cd36680f85b2d93996c874e398cd99a6ccd846ece1d9b03a71e70e0f9c1e638359ab439c738734e6873b0ec6d06ad620
  decide +kernel

theorem part_llrlrllrrllrrrlrrrlrrr : start.l.l.r.l.r.l.l.r.r.l.l.r.r.r.l.r.r.r.l.r.r.r.ok := by
  apply Work.checked _ 0x7c38d9b1a9acd8d9b0399ce1e6c783cd8ec6b01e71e0ecd83d33b1cd81d9b01d3b8f03ce3c1d9b01ccd635399b31ccc0e73879c1b3336661e70eccd9cc0ec766ce03b33661ec1e6c3c71e80ec767386ce701d8eb8d607999d30f3360ecd86bb380359acd40f9c3ccd81b8f31c1f383a706acd96a1d9b0e39c39a7343b361d8739a0ea46eb3660ddc0f3871dc383d99cc1bb36079c38f387035b0e738f0c736731cce7061e38cd4d9b168738e738dc30e69e3c335060
  decide +kernel

theorem part_llrlrllrrllrrrlrrrlrr : start.l.l.r.l.r.l.l.r.r.l.l.r.r.r.l.r.r.r.l.r.r.ok :=
  Work.join start.l.l.r.l.r.l.l.r.r.l.l.r.r.r.l.r.r.r.l.r.r (by decide +kernel) part_llrlrllrrllrrrlrrrlrrl part_llrlrllrrllrrrlrrrlrrr

theorem part_llrlrllrrllrrrlrrrlr : start.l.l.r.l.r.l.l.r.r.l.l.r.r.r.l.r.r.r.l.r.ok :=
  Work.join start.l.l.r.l.r.l.l.r.r.l.l.r.r.r.l.r.r.r.l.r (by decide +kernel) part_llrlrllrrllrrrlrrrlrl part_llrlrllrrllrrrlrrrlrr

theorem part_llrlrllrrllrrrlrrrl : start.l.l.r.l.r.l.l.r.r.l.l.r.r.r.l.r.r.r.l.ok :=
  Work.join start.l.l.r.l.r.l.l.r.r.l.l.r.r.r.l.r.r.r.l (by decide +kernel) part_llrlrllrrllrrrlrrrll part_llrlrllrrllrrrlrrrlr

theorem part_llrlrllrrllrrrlrrrr : start.l.l.r.l.r.l.l.r.r.l.l.r.r.r.l.r.r.r.r.ok := by
  apply Work.checked _ 0x766d1ad35a1b635a0eb4d68d9366b46c83b4d9635a6c369ab46b4da07d0b69e91b1b4e26cda8d8d9b6440ecb939721d99b311ae716c9ce2e643c73866b2d9a6883b3631d99cc1da6d1ad35a1b68da0ed8cd9365b2076638f2e4e5a1db1a6cc40d5b30ecda368d9b0da7076699b31aad41d38e70cd97274a69b535a5a36686ab669a8399b1e1ad64ea81d6935a399b1e1d49b3630795a3b32d0ecda36c366c366c6cd1b360766b1a9b361b34d36680ea747596c935d20750
  decide +kernel

theorem part_llrlrllrrllrrrlrrr : start.l.l.r.l.r.l.l.r.r.l.l.r.r.r.l.r.r.r.ok :=
  Work.join start.l.l.r.l.r.l.l.r.r.l.l.r.r.r.l.r.r.r (by decide +kernel) part_llrlrllrrllrrrlrrrl part_llrlrllrrllrrrlrrrr

theorem part_llrlrllrrllrrrlrr : start.l.l.r.l.r.l.l.r.r.l.l.r.r.r.l.r.r.ok :=
  Work.join start.l.l.r.l.r.l.l.r.r.l.l.r.r.r.l.r.r (by decide +kernel) part_llrlrllrrllrrrlrrl part_llrlrllrrllrrrlrrr

theorem part_llrlrllrrllrrrlr : start.l.l.r.l.r.l.l.r.r.l.l.r.r.r.l.r.ok :=
  Work.join start.l.l.r.l.r.l.l.r.r.l.l.r.r.r.l.r (by decide +kernel) part_llrlrllrrllrrrlrl part_llrlrllrrllrrrlrr

theorem part_llrlrllrrllrrrl : start.l.l.r.l.r.l.l.r.r.l.l.r.r.r.l.ok :=
  Work.join start.l.l.r.l.r.l.l.r.r.l.l.r.r.r.l (by decide +kernel) part_llrlrllrrllrrrll part_llrlrllrrllrrrlr

theorem part_llrlrllrrllrrrrl : start.l.l.r.l.r.l.l.r.r.l.l.r.r.r.r.l.ok := by
  apply Work.checked _ 0x1
  decide +kernel

theorem part_llrlrllrrllrrrrrl : start.l.l.r.l.r.l.l.r.r.l.l.r.r.r.r.r.l.ok := by
  apply Work.checked _ 0x6d9a6ccd0d6ce274ecd8c19b34d99b03e871ad478ec370e9d86cf03acd6875a6cd03ce39c39c1d9b1b361b360799b1ce3983b33366c680dc6738e706ce33671b381e719ce39c0ecd8e47666cc035a835c74f323d0b687638e70bd3361d99b1b30756a3c5ad81d3ac3738c87668eccd6c0e7410
  decide +kernel

theorem part_llrlrllrrllrrrrrr : start.l.l.r.l.r.l.l.r.r.l.l.r.r.r.r.r.r.ok := by
  apply Work.checked _ 0x73356b0f1c759c3b360ec76079b1cd83b36366366c6cc079c6c3b368d9b0d9b03ce39c39c7381d9b1b361b4d8d9b006e3c367619ceb0d9d80ecce71ce0766c66cd8d9b006ad983d38779819d9a6cd0ecd3666c0eb51d6b03ccd8e66c1d99b1b38d981d5ac3c66ad603b34d9b07666c6ccd81d5ac3acd681e71cc738e60ecd8d98d9b1b3603b34d9a1ad99b3300e0f1c6c5e71b0ecd8da366c0f336399b06b6669b33603ad1d6875a8e5d03d8ce61d9c66ccd981d63ad02738e70e71ce0bab51cf0dc356b06e7c1ce1ce39e046e71ce1ce13738e70e71ce087669b34396cd399a0f47639c39c3683c6e2e1b9c738738410
  decide +kernel

theorem part_llrlrllrrllrrrrr : start.l.l.r.l.r.l.l.r.r.l.l.r.r.r.r.r.ok :=
  Work.join start.l.l.r.l.r.l.l.r.r.l.l.r.r.r.r.r (by decide +kernel) part_llrlrllrrllrrrrrl part_llrlrllrrllrrrrrr

theorem part_llrlrllrrllrrrr : start.l.l.r.l.r.l.l.r.r.l.l.r.r.r.r.ok :=
  Work.join start.l.l.r.l.r.l.l.r.r.l.l.r.r.r.r (by decide +kernel) part_llrlrllrrllrrrrl part_llrlrllrrllrrrrr

theorem part_llrlrllrrllrrr : start.l.l.r.l.r.l.l.r.r.l.l.r.r.r.ok :=
  Work.join start.l.l.r.l.r.l.l.r.r.l.l.r.r.r (by decide +kernel) part_llrlrllrrllrrrl part_llrlrllrrllrrrr

theorem part_llrlrllrrllrr : start.l.l.r.l.r.l.l.r.r.l.l.r.r.ok :=
  Work.join start.l.l.r.l.r.l.l.r.r.l.l.r.r (by decide +kernel) part_llrlrllrrllrrl part_llrlrllrrllrrr

theorem part_llrlrllrrllr : start.l.l.r.l.r.l.l.r.r.l.l.r.ok :=
  Work.join start.l.l.r.l.r.l.l.r.r.l.l.r (by decide +kernel) part_llrlrllrrllrl part_llrlrllrrllrr

theorem part_llrlrllrrll : start.l.l.r.l.r.l.l.r.r.l.l.ok :=
  Work.join start.l.l.r.l.r.l.l.r.r.l.l (by decide +kernel) part_llrlrllrrlll part_llrlrllrrllr

theorem part_llrlrllrrlrl : start.l.l.r.l.r.l.l.r.r.l.r.l.ok := by
  apply Work.checked _ 0x7fb04dd60c2d72e9d6c117722dc9e66ce063e63b3839cbc43c1d9e2f11b3b31d981b03d07ba3b1a3e07b386d1ce9d0730793b30f2e4d87674e1b361b01d3a7640fa333b336764ec86cecc7606c1d9c738d8f1c3ac747386076718f63360f3364e1d99c0793b30c07a0fe71ce07ce339c73807a3e7103dd99b3606d6b581ec8f4031f6672e4d839dc6c78e10ecc71ae71cc4db336620f271ce079999d9b1ce0ece8d8d83b36a3661d9a6cc0eb46b70759ad0e83d1d3a1e8ea7006bb31c6cb36c87638d999a1ce39c0e666ccda9ab1b351ce639b0074ec8e9d900
  decide +kernel

theorem part_llrlrllrrlrrllllll : start.l.l.r.l.r.l.l.r.r.l.r.r.l.l.l.l.l.l.ok := by
  apply Work.checked _ 0x6bac71cb5b0d87336568764e398399736366c359ad0e6c6d03b8e1d99cb9360764e3b361b3397241f23b27072cd8d68e6658e71672c67334e6d1b0a366c5a6b62d0d96cd86d1cb3633671e161b2e34d9b1681cce5b363c2766730f4c0eb1cb70766b838399e8e98365a7529ad2ba51a9b4d65b23566b4b4359a80
  decide +kernel

theorem part_llrlrllrrlrrlllllrl : start.l.l.r.l.r.l.l.r.r.l.r.r.l.l.l.l.l.r.l.ok := by
  apply Work.checked _ 0x77b182e5cb939c4e5c9d886e398f0d69cb46cc6cd5a366d046e783e0e65b2738b6643cc71cd61cd391cec399c86d334e5a6d1b0878ce39969d8b439726c6ae6623c6c6b91e3c3721ab6626cdb362366d0dad1b42e9079726c3b8d8f1c23c5ce2e6e44e5c9b621d38e63c3569ad2e46d3686e355a366d043cb4d872d99cc478d38e71a738d84dc6c65b2d9a6880fc2799c1d9c3b9c5d881e9c1b936359a99b35a3586e0e66c7386b547839c6cb361b365c8763c36d06b646ce36ab4359d0e66d86cec09e33aa3990d9996cd89b4d68d8db46d0b97311ccb536a7685b20d6d36366c347666cc3ab5078dc2d99a6cda398366c6ad660ecd34d9b1ab07aa07638d9b19d1ccd88eb467333500
  decide +kernel

theorem part_llrlrllrrlrrlllllrr : start.l.l.r.l.r.l.l.r.r.l.r.r.l.l.l.l.l.r.r.ok := by
  apply Work.checked _ 0x7ccce69c9ccc1cecd8c876638f2cd872d6907938ec9c0f3a635b34e62756a3b039b1ccf1839d3a1ce980
  decide +kernel

theorem part_llrlrllrrlrrlllllr : start.l.l.r.l.r.l.l.r.r.l.r.r.l.l.l.l.l.r.ok :=
  Work.join start.l.l.r.l.r.l.l.r.r.l.r.r.l.l.l.l.l.r (by decide +kernel) part_llrlrllrrlrrlllllrl part_llrlrllrrlrrlllllrr

theorem part_llrlrllrrlrrlllll : start.l.l.r.l.r.l.l.r.r.l.r.r.l.l.l.l.l.ok :=
  Work.join start.l.l.r.l.r.l.l.r.r.l.r.r.l.l.l.l.l (by decide +kernel) part_llrlrllrrlrrllllll part_llrlrllrrlrrlllllr

theorem part_llrlrllrrlrrllllrll : start.l.l.r.l.r.l.l.r.r.l.r.r.l.l.l.l.r.l.l.ok := by
  apply Work.checked _ 0x79ce1b703c6762e71372720f38e70e71ce0738e6c39ce0e65b2738b99035b361b4d8e65b891e3c359b0e71b8763705ab6483e387726c1dc738739c0dc78738b9c4e5c81d9b0e672c8e66cd86b9368e65ce240d59b2c5d4a6b58b474ac6e2ce58b65b6314d96732c5ad928d6c5a74a0dc9b1b4d68d8da7309ccd8f0d5ac8ec1b9c39c3d61c356c8d9c6d86b3a1ccdb0d9d07435aad69a1872ce366c4e719d8e16b988e5d19ce2d06b67193b3361d0f17333986cd8d65b330769b1ad9a0eb40dcb1ccce8d9b11d68ce5d181ab959d2a60
  decide +kernel

theorem part_llrlrllrrlrrllllrlr : start.l.l.r.l.r.l.l.r.r.l.r.r.l.l.l.l.r.l.r.ok := by
  apply Work.checked _ 0x798f33726c0eccd9b07399ac83e47938366c746b29b2ce58b65d251b362d35a5a1ad68d8d66c7472ca36569b362d039c6b6664ead1873639a9d30733c6c1aacd4d35b1ad3546ac0
  decide +kernel

theorem part_llrlrllrrlrrllllrl : start.l.l.r.l.r.l.l.r.r.l.r.r.l.l.l.l.r.l.ok :=
  Work.join start.l.l.r.l.r.l.l.r.r.l.r.r.l.l.l.l.r.l (by decide +kernel) part_llrlrllrrlrrllllrll part_llrlrllrrlrrllllrlr
