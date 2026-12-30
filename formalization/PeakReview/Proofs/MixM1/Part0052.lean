module

public import PeakReview.Proofs.MixM1.Part0051

/-! Mixed root 1, leaves 1021185 through 1040620 of the proposed subdivision.
The unsigned trace checks both children even if an earlier guard could have closed their parent. -/

@[expose] public section

namespace StatePeaks.Proof.Mesh.Fast.M1

set_option maxHeartbeats 40000000
set_option maxRecDepth 32768

theorem part_rlrrllrllrll : start.r.l.r.r.l.l.r.l.l.r.l.l.ok := by
  apply Work.checked _ 0x75b0f0b64ecd875a1732371ce1e3706cd8d9b0d9b1b3607339c39c738366c6cd86cd8d9b01ce39c3b1c3ad439c738738e7070738e366c6c6cd839c738738e706cd8d9b0d9b1b36039c72738e706cd8d9b01365a9b2d46ce70d9ce0d9b1b361b36366c0d731ae61b363366c6cd80e71ce1ce39c19ccd8e66c30d9ce1b39c1b36366c366c6cd81ae635cc366c6cd86cd8d9b01ce39c39c738339c731ce398608
  decide +kernel

theorem part_rlrrllrllrlr : start.r.l.r.r.l.l.r.l.l.r.l.r.ok := by
  apply Work.checked _ 0x767386ce703acd7302ecd8766c13b39c35ce075cc6d81766c3b3608e9d1b366c366cd81b35b31ad981b3366c3666cd8366c6cd86cd8d9b0366cd86cd9b06cd8d9b0da6d1b3601d3a399b3686ccd9b40e71ad98d9b380d99b361b36366c1b36366c366c6cd81b366c366cd8366d1b361b368d9b004ecd87705d68c9e743ce0bad87846e9d0dce0ec761b3366c3666cd81ce366cd86cd9b00dd3a1b9c1d8ec3666cd86ccd9b039c6cd9b0d9b36008
  decide +kernel

theorem part_rlrrllrllrl : start.r.l.r.r.l.l.r.l.l.r.l.ok :=
  Work.join start.r.l.r.r.l.l.r.l.l.r.l (by decide +kernel) part_rlrrllrllrll part_rlrrllrllrlr

theorem part_rlrrllrllrrl : start.r.l.r.r.l.l.r.l.l.r.r.l.ok := by
  apply Work.checked _ 0x1d8cb64eb465b239c738738e706cd8d9b0d9b1b3607339c399ce0d9b19b3630738e70e71ce0ed0e71ce1ce39c18738e70dc738366c6cd86cd8d9b0399ce1cce706cd8d9b0d9b1b36039c738738e70768738e70e71ce0c1365a6cb51b39c36738366c66cd8c35cc6b986cd8cd9b1839c731ce39866cd3668c367386ce706cd8cd9b186b98d730d9b19b3630738e639c730cd9a7334608
  decide +kernel

theorem part_rlrrllrllrrr : start.r.l.r.r.l.l.r.l.l.r.r.r.ok := by
  apply Work.checked _ 0x1d99b30eb3582ecd875a13b33661d66b05d9b0eb608d9ad98d6cc1b6c6d81b366c366cd8366c6cd86cd8d9b036c6d86cd8d9b0d9b1b3601b35b31adb1836d8db0366cd86cd9b06cd8d9b0d9b1b3606d8db0d9b1b361b36366c013ad8716c9d9b0ec2f191b636c39c6cd9b0d9b3606cd6b1ad6036e1b61ce366cd86cd9b0366b635b008
  decide +kernel

theorem part_rlrrllrllrr : start.r.l.r.r.l.l.r.l.l.r.r.ok :=
  Work.join start.r.l.r.r.l.l.r.l.l.r.r (by decide +kernel) part_rlrrllrllrrl part_rlrrllrllrrr

theorem part_rlrrllrllr : start.r.l.r.r.l.l.r.l.l.r.ok :=
  Work.join start.r.l.r.r.l.l.r.l.l.r (by decide +kernel) part_rlrrllrllrl part_rlrrllrllrr

theorem part_rlrrllrll : start.r.l.r.r.l.l.r.l.l.ok :=
  Work.join start.r.l.r.r.l.l.r.l.l (by decide +kernel) part_rlrrllrlll part_rlrrllrllr

theorem part_rlrrllrlrlll : start.r.l.r.r.l.l.r.l.r.l.l.l.ok := by
  apply Work.checked _ 0x73366c6c6cd86cd8eb4366c1d9b18ecd8e41ae5267968eb43ab583d13ae636875b1ad0766c6b61ad3a0759ad0eb4d683ad35a03b3636476ccc9b591b4d86cd8d80ecd8d91db1b1b3603a7515d99b343ad4248
  decide +kernel

theorem part_rlrrllrlrllrlll : start.r.l.r.r.l.l.r.l.r.l.l.r.l.l.l.ok := by
  apply Work.checked _ 0x1
  decide +kernel

theorem part_rlrrllrlrllrllrl : start.r.l.r.r.l.l.r.l.r.l.l.r.l.l.r.l.ok := by
  apply Work.checked _ 0x6cd8db0d9b0d9b1b361b360da9b3670d8d70b6c6c6cd846cd5b38a1b36a366c1b366c725b36366c235ca4d9b51b360366c9b3707564eb40
  decide +kernel

theorem part_rlrrllrlrllrllrrl : start.r.l.r.r.l.l.r.l.r.l.l.r.l.l.r.r.l.ok := by
  apply Work.checked _ 0x766d1b1b363683acd4d3669ac0d6cd89af1e119b34d7266c1d638e70ce71d878f03b3631d9b183359acab40
  decide +kernel

theorem part_rlrrllrlrllrllrrr : start.r.l.r.r.l.l.r.l.r.l.l.r.l.l.r.r.r.ok := by
  apply Work.checked _ 0x6cd99b361b196cd8d92366d4366c6cd8366cd8cb66c724749b3630d9b1b361b1b361cce70d9b1b360d9b05b36366c366c6cd826cd8d9b0dc6cd86cd9b06cd82d9b1b36a1b36366c11b636366c2db1b1b361366c6cd86cd8d9b05b36366c366c6cd821ccd9b0d8e92d9b1b384e71b361b1b361b363671b360d9b05b36366c366c6cd82356a6cd8d8d9b0b66c6c6cd841b36366c366c6c2d9b1b361b36361366d46cd6a1b36366c16cd5d8c8d9b50d9b1b3608e71ce1c9ce8ec367381b3639c6c399b1ce360e6731d9b073363b3404d9b196cd8d9c26cd8d9b0d9b1b60b66c6cd86cd8d9b046ce70d9b0d9d86cc20
  decide +kernel

theorem part_rlrrllrlrllrllrr : start.r.l.r.r.l.l.r.l.r.l.l.r.l.l.r.r.ok :=
  Work.join start.r.l.r.r.l.l.r.l.r.l.l.r.l.l.r.r (by decide +kernel) part_rlrrllrlrllrllrrl part_rlrrllrlrllrllrrr

theorem part_rlrrllrlrllrllr : start.r.l.r.r.l.l.r.l.r.l.l.r.l.l.r.ok :=
  Work.join start.r.l.r.r.l.l.r.l.r.l.l.r.l.l.r (by decide +kernel) part_rlrrllrlrllrllrl part_rlrrllrlrllrllrr

theorem part_rlrrllrlrllrll : start.r.l.r.r.l.l.r.l.r.l.l.r.l.l.ok :=
  Work.join start.r.l.r.r.l.l.r.l.r.l.l.r.l.l (by decide +kernel) part_rlrrllrlrllrlll part_rlrrllrlrllrllr

theorem part_rlrrllrlrllrlr : start.r.l.r.r.l.l.r.l.r.l.l.r.l.r.ok := by
  apply Work.checked _ 0x1b35b2366d4366d46cd8366e32d7339c1b1b4e11b356a1b36a366c0d6c9ad1ab71c4d74e886b64d6c8d6a6b9c41b636c2dce1b61b361b98db0d9b04e9d16cd9b0d99b3608da6d86d85b3636c366c26cd9b0d9b360b66c6cd86cd8d9b043996d9b0d8da6c274e2db19b361b636366c11ab9539b61b616cd8d9b0d9b080d9b1b361b6361b363366c61b719356cd9b0db08f38e704d9adb1918d9b19b36366c1b363366c6cd816cd8cd9b1c89b366c56cd8c8c0d9b1b1b361b3636366c1ad35b2366b50d9ad1b360da9ccb6b1b61cd846cd5b38a1b356a366c06cd8d9366c6cd83666c9b336602
  decide +kernel

theorem part_rlrrllrlrllrl : start.r.l.r.r.l.l.r.l.r.l.l.r.l.ok :=
  Work.join start.r.l.r.r.l.l.r.l.r.l.l.r.l (by decide +kernel) part_rlrrllrlrllrll part_rlrrllrlrllrlr

theorem part_rlrrllrlrllrr : start.r.l.r.r.l.l.r.l.r.l.l.r.r.ok := by
  apply Work.checked _ 0x6cd8d8d9b0d9b1c9b36366c0d999b33643656ca4b66c6c9b36366c1b3364d99b30766c66c8ecd33506cad9b124
  decide +kernel

theorem part_rlrrllrlrllr : start.r.l.r.r.l.l.r.l.r.l.l.r.ok :=
  Work.join start.r.l.r.r.l.l.r.l.r.l.l.r (by decide +kernel) part_rlrrllrlrllrl part_rlrrllrlrllrr

theorem part_rlrrllrlrll : start.r.l.r.r.l.l.r.l.r.l.l.ok :=
  Work.join start.r.l.r.r.l.l.r.l.r.l.l (by decide +kernel) part_rlrrllrlrlll part_rlrrllrlrllr

theorem part_rlrrllrlrlrllll : start.r.l.r.r.l.l.r.l.r.l.r.l.l.l.l.ok := by
  apply Work.checked _ 0x1
  decide +kernel

theorem part_rlrrllrlrlrlllrl : start.r.l.r.r.l.l.r.l.r.l.r.l.l.l.r.l.ok := by
  apply Work.checked _ 0x7666c9b336683ab535b20eb35a369d03b3391d96c8756a0ecd8d68d6c741d69ad1a1d9b1ad0eb3603b362b66c64d9b1b361b63616cd8d6366c6cd82355b26b4cd98b5a90d9b3632d9b191b36656ac81ad99cc5ad26b2d9b1a8ba91ab51b5366c6ce16cb648d9b2d00ecd8d91d5b2d989ab5a46cd1b36a36c07669b383ab56a4d723536a6d46cd00
  decide +kernel

theorem part_rlrrllrlrlrlllrr : start.r.l.r.r.l.l.r.l.r.l.r.l.l.l.r.r.ok := by
  apply Work.checked _ 0x7956ac9b363668d9b0b599b36311ab4d69721b39c56ccc8d9ab5035acb4da9635366acb646cd40f3b3831e336731ce066cd8d6366c6cd0b596cd344d65b34d45b5236a966a366c6cd86cd85b363668db1b09b363668d9b1b360b669a6cd635846cd33662d5a4d5ad317481b63b870d9cc399cc679c33ca3b1c76380ed8d9b0d9b076698ecd34d9a035e274f320ea5699ad3366c68baa4d6b258e540ecd995ac8d9ac366c6c1d9b29a6cd8d906b66c6b46cd85accda626cd34d9b1ac2d6b246b4b3946cd8ad999366c6cd1b3616cd34db1b08d569ab52e903d1e85d4ad2d5a5c9ab598b1a80
  decide +kernel

theorem part_rlrrllrlrlrlllr : start.r.l.r.r.l.l.r.l.r.l.r.l.l.l.r.ok :=
  Work.join start.r.l.r.r.l.l.r.l.r.l.r.l.l.l.r (by decide +kernel) part_rlrrllrlrlrlllrl part_rlrrllrlrlrlllrr

theorem part_rlrrllrlrlrlll : start.r.l.r.r.l.l.r.l.r.l.r.l.l.l.ok :=
  Work.join start.r.l.r.r.l.l.r.l.r.l.r.l.l.l (by decide +kernel) part_rlrrllrlrlrllll part_rlrrllrlrlrlllr

theorem part_rlrrllrlrlrllr : start.r.l.r.r.l.l.r.l.r.l.r.l.l.r.ok := by
  apply Work.checked _ 0x1b36399b0d9b1ce60ed919e8d47aa33c61d968eb43ad47a0ead1d8756b23c0366c6cd86cd8d9b06e761e136f3839c37473823b8cec71e381a378a6f98761b847a8ce738c80ecd8d9b0d9b0766ad1ad1b36360766c6cd86cd8d9b03745ab98ba4ea58d3996b49b33c62dac91b3500db1b1b386cd8d9b0d9b1b361b1b360759b43ad35a0f2d1d5a0e7474e8367a371475b1c3d306ceb46399d68ed00766c726cd8d9b03b36364773349ab5a91b4d1b363600c
  decide +kernel

theorem part_rlrrllrlrlrll : start.r.l.r.r.l.l.r.l.r.l.r.l.l.ok :=
  Work.join start.r.l.r.r.l.l.r.l.r.l.r.l.l (by decide +kernel) part_rlrrllrlrlrlll part_rlrrllrlrlrllr

theorem part_rlrrllrlrlrlr : start.r.l.r.r.l.l.r.l.r.l.r.l.r.ok := by
  apply Work.checked _ 0x1b370d93ad3a1d1d98758e39c0eca76660ce8ecd8d9b0d9b07669c8ed3634db1a0766c723b2d9078aeac524
  decide +kernel

theorem part_rlrrllrlrlrl : start.r.l.r.r.l.l.r.l.r.l.r.l.ok :=
  Work.join start.r.l.r.r.l.l.r.l.r.l.r.l (by decide +kernel) part_rlrrllrlrlrll part_rlrrllrlrlrlr

theorem part_rlrrllrlrlrrlll : start.r.l.r.r.l.l.r.l.r.l.r.r.l.l.l.ok := by
  apply Work.checked _ 0x1
  decide +kernel

theorem part_rlrrllrlrlrrllrllll : start.r.l.r.r.l.l.r.l.r.l.r.r.l.l.r.l.l.l.l.ok := by
  apply Work.checked _ 0x7659ab660eb1da83acd6876740f3275874e83b34d6c1ce1d9b076638e703ab669a1e876a3875b0e3d18766c6b1b360eb60eb3366c61d683b361d6875b0e075b0e3d18eb43b361c75b0e1d9b00ed8d8d9b0766c6d1b360769ab1b361b4da366c0ecd8d6366b1b3403b363366c6cd81d98ecd81d99b360eb35b01e64ecc3b27660764e39c33b36366c1d8738766c38e701d9b46c6cd83b363366c6cd8035ad2b30
  decide +kernel

theorem part_rlrrllrlrlrrllrlllr : start.r.l.r.r.l.l.r.l.r.l.r.r.l.l.r.l.l.l.r.ok := by
  apply Work.checked _ 0x1b6c783666cd83a4db63b0e781b36366c361bc71e3c0e66ce1b36366c03666cc6cd875a3b06b4f41b366366c3b470f467a30d99b31b3661d9a3c1d8cead1da00e71d3866cd8f49c36731d4eb01d68ec3b1c3c783c678c7698e1d8f43ad1e83ad35a1d80378c7336619b3398d9b0eb1d60d69e06cdc33b3475a1d68e1e8f00d99a6d2da4e360
  decide +kernel

theorem part_rlrrllrlrlrrllrlll : start.r.l.r.r.l.l.r.l.r.l.r.r.l.l.r.l.l.l.ok :=
  Work.join start.r.l.r.r.l.l.r.l.r.l.r.r.l.l.r.l.l.l (by decide +kernel) part_rlrrllrlrlrrllrllll part_rlrrllrlrlrrllrlllr

theorem part_rlrrllrlrlrrllrllr : start.r.l.r.r.l.l.r.l.r.l.r.r.l.l.r.l.l.r.ok := by
  apply Work.checked _ 0x1ad5a5ab66272e46b1acb5a4d696b588d9835d38f09d3ca1752b2e5a5b49ad8ba46a0
  decide +kernel

theorem part_rlrrllrlrlrrllrll : start.r.l.r.r.l.l.r.l.r.l.r.r.l.l.r.l.l.ok :=
  Work.join start.r.l.r.r.l.l.r.l.r.l.r.r.l.l.r.l.l (by decide +kernel) part_rlrrllrlrlrrllrlll part_rlrrllrlrlrrllrllr

theorem part_rlrrllrlrlrrllrlrlll : start.r.l.r.r.l.l.r.l.r.l.r.r.l.l.r.l.r.l.l.l.ok := by
  apply Work.checked _ 0x6cda8d9b0d9b1b360bb19b51ce3986cd8e67304da9b51bc64de70f086cda8d9bc641732e6c7613c716cd9b0db3608d5b3629cdb0db0b66c6cd86cd8436a6aec711b356cd8c823ac75a1da3b41d68e3ad870763b383ac70738e70e71ce0ec761cec06cde3239c6c3c786c738d839c6b39c587668738e70ecd804
  decide +kernel

theorem part_rlrrllrlrlrrllrlrllr : start.r.l.r.r.l.l.r.l.r.l.r.r.l.l.r.l.r.l.l.r.ok := by
  apply Work.checked _ 0x1b9937388d78a6b5b361e10da6d46cde282f19c6cd8c9db0f0b66c6cd86d8db046b3539b1b616d8d8d9b08768ce65b363708e71ace54136a6d1af3879c13763b086d4da35e70f09bb1d841763b0b99b361ce366c139c5b366c366cd82366cd86cd9b05b36366c366c6cd826db0db60b66c6cd86cd8d9b043b1c5ce366c39b3609ce2e71b361b366c11cd8ec2db1b1b36139b61b6c16cd8d9b0d9b1b360823ad47a1cd475a38f461d5ac3ad83c7683b361c75b0e0738e6a3ad0ecd871ce1ce39c06bb61e135d8f308d5b632732d9b361d3610da9adb61e11e38e65cd8c836c65b36366c26db0db60b66c6cd86cd8d9b046d8db0e6c36666ccd983473536c7866cd8d9b08e716ccc6b404
  decide +kernel

theorem part_rlrrllrlrlrrllrlrll : start.r.l.r.r.l.l.r.l.r.l.r.r.l.l.r.l.r.l.l.ok :=
  Work.join start.r.l.r.r.l.l.r.l.r.l.r.r.l.l.r.l.r.l.l (by decide +kernel) part_rlrrllrlrlrrllrlrlll part_rlrrllrlrlrrllrlrllr

theorem part_rlrrllrlrlrrllrlrlr : start.r.l.r.r.l.l.r.l.r.l.r.r.l.l.r.l.r.l.r.ok := by
  apply Work.checked _ 0x6cd9b0e6cd8366c371b361b366c1b360b66c6d4da1b36369b4137386d86cd86e70db0d9b05b36369b0d9b1b4d82366c6cd86cd8d9b05b36a366f14366d1b3609b36366c366c6cd82da6d1af61c4dd8ec21b4da3729bc710439d1b361b366c1b361d38d99b30d9b360d9b05b36366d0d9b1b3609b9c36e0d9b0dce1b9c1b360b66c6d3686cd8d9b411b36366c3666cd86c6c2d9b1b361b3636c1366c6cd86cd8d9b05b4da366e64366c6cd820
  decide +kernel

theorem part_rlrrllrlrlrrllrlrl : start.r.l.r.r.l.l.r.l.r.l.r.r.l.l.r.l.r.l.ok :=
  Work.join start.r.l.r.r.l.l.r.l.r.l.r.r.l.l.r.l.r.l (by decide +kernel) part_rlrrllrlrlrrllrlrll part_rlrrllrlrlrrllrlrlr

theorem part_rlrrllrlrlrrllrlrr : start.r.l.r.r.l.l.r.l.r.l.r.r.l.l.r.l.r.r.ok := by
  apply Work.checked _ 0x1b3366c366c6cd83666cd86c3c66ce46c2d9b1b361b36139c6cd8738d9b06cd8763c366cc39c6cd8366c16cd8d9b4366c6cd82366c65b36326cd8d9b0db1b0b66c6cd86cd8dc10e956cd8a738e70d9b31b360d9a6cd86c399b3986c2d9b1b361b63611b366c65b363920d9d3c1d70ecda06e39d05d9a3ad0ecd870ec7383b361c73826cda8f1e1b0e786c763b0d82ecd871d68e1ce398766c38eb61c39c73811d63ad0ea70cecd8da1d69d075b1b43b075a3acd683b347039c7386763b0ecd0ec761cec031aba678536731d3a61b3705d98e3b3618e71ce0e99ce08d9d3b0e70cb9c738640
  decide +kernel

theorem part_rlrrllrlrlrrllrlr : start.r.l.r.r.l.l.r.l.r.l.r.r.l.l.r.l.r.ok :=
  Work.join start.r.l.r.r.l.l.r.l.r.l.r.r.l.l.r.l.r (by decide +kernel) part_rlrrllrlrlrrllrlrl part_rlrrllrlrlrrllrlrr

theorem part_rlrrllrlrlrrllrl : start.r.l.r.r.l.l.r.l.r.l.r.r.l.l.r.l.ok :=
  Work.join start.r.l.r.r.l.l.r.l.r.l.r.r.l.l.r.l (by decide +kernel) part_rlrrllrlrlrrllrll part_rlrrllrlrlrrllrlr

theorem part_rlrrllrlrlrrllrrlll : start.r.l.r.r.l.l.r.l.r.l.r.r.l.l.r.r.l.l.l.ok := by
  apply Work.checked _ 0x1b368d9b643c66d1b360da9af1c46b6626cd6a3a0d9b1b64db21b4da36c9b641aec761374e88d9acd86cd66b04d5d8e26bb1d846cdc3667339820ecd8d6366b46cd06b56b4c1b6c3d0d6672e4d8d60d9ccd9b073986e4dc1d40eb51e1e8c768cf18763d0eb47a0ec78763c0768cf18f466c3ad1d875b0f075a38e606d37236a6d90ed471e351ea339a835ca6adce1e11cce670c7a33678a3ac0766c6cd86cd8d9b03b34d4d9b1b340eace58d9a36a6cb1b3606b596cd3500c
  decide +kernel

theorem part_rlrrllrlrlrrllrrllr : start.r.l.r.r.l.l.r.l.r.l.r.r.l.l.r.r.l.l.r.ok := by
  apply Work.checked _ 0x1d8db0e71b361ce366c0f3a1dc1d8f0d9b3630e786cd80d9b1b361b33998d9b0d8d9b036c786cd86d8db0e71b361b8d9b01b36366c366c6cd80d9b1b361b36366c1b368d9b0d9b1b3606cd8d9b0d9b1b360da6c75c26d368ec40f387a76073366730f47c1b366c60798f19b336606d8ce6c366c3699b631b360ec71e30e6c66cce6c1b3366c1d9b0f1e01b9d0ee0e761b361ce366c0f4e879c1d8ec366c66cd8c3c71b3603667331b361b1b361ce339c6366c3699d8c6cd83b4678c06cd8d9b0e6366c39c730f19cc73361d68e8ec740d9b1b361e3363c66c1b368d9b50f466c78cd80356b330
  decide +kernel

theorem part_rlrrllrlrlrrllrrll : start.r.l.r.r.l.l.r.l.r.l.r.r.l.l.r.r.l.l.ok :=
  Work.join start.r.l.r.r.l.l.r.l.r.l.r.r.l.l.r.r.l.l (by decide +kernel) part_rlrrllrlrlrrllrrlll part_rlrrllrlrlrrllrrllr

theorem part_rlrrllrlrlrrllrrlr : start.r.l.r.r.l.l.r.l.r.l.r.r.l.l.r.r.l.r.ok := by
  apply Work.checked _ 0x1ec78399b34339cdb0e706cd8d9b0d86f19b636c0e66c6ccd9b00e6731d26cd8d9b0d8d9b0d99c9b3661cc6cd80d9b19b36399b06cd8cd9c74ce603e26b6466cccd9b0f1c31ccd8b99cc60e565ab668b6a4e5a350e6731ce1d33a399b06cd8d9b0ec71e8c73398366c71e3398eb01d9b1c8eccd983b363668d9b1b3607596cd3501d68ec3b1c3a71d383ace8747661d4e39c0ecd8e7076c69b340750
  decide +kernel

theorem part_rlrrllrlrlrrllrrl : start.r.l.r.r.l.l.r.l.r.l.r.r.l.l.r.r.l.ok :=
  Work.join start.r.l.r.r.l.l.r.l.r.l.r.r.l.l.r.r.l (by decide +kernel) part_rlrrllrlrlrrllrrll part_rlrrllrlrlrrllrrlr

theorem part_rlrrllrlrlrrllrrrllll : start.r.l.r.r.l.l.r.l.r.l.r.r.l.l.r.r.r.l.l.l.l.ok := by
  apply Work.checked _ 0x6d935ce235e29ab7387843d19ae6478cd5e28395cd8c9ce2e71b361b63611b63c3666cc31e8ce65b363235a6a0db26d91cbb1e6135d8ec21ae9d84dce2365ad9b0db09b2dce1b9c1073a2d9b361b366c13716cd9b0d9b3608dce1b6c1b363366c61b68db60d9b19b36304ec785b36366c36c6d8273c2d9b361ce366c11b63c3666cd836d8736c1b363366c6082
  decide +kernel

theorem part_rlrrllrlrlrrllrrrlllr : start.r.l.r.r.l.l.r.l.r.l.r.r.l.l.r.r.r.l.l.l.r.ok := by
  apply Work.checked _ 0x1b64db235d8ec26ba7610dcc9b646bb61e135d8f3082dc5ad9b0d9b3609b2db386b66c11b9c3b60b66c6cd86cd8d9b04f1da16cd8d9b0d9b1b3608738b66cd874d84e716cd9b0d9b3608ec65b36366c26db0db60b66c6cd86cd8d9b041369b46d936c86d368dd3b09b9c4172ec76135d8ec239d16cd9b0d9b3609b8b66cd86cd9b04365b66c35b3609b2db1b9c11d8ec2d9b1b361b36366c139e173366c39c6cd8208
  decide +kernel

theorem part_rlrrllrlrlrrllrrrlll : start.r.l.r.r.l.l.r.l.r.l.r.r.l.l.r.r.r.l.l.l.ok :=
  Work.join start.r.l.r.r.l.l.r.l.r.l.r.r.l.l.r.r.r.l.l.l (by decide +kernel) part_rlrrllrlrlrrllrrrllll part_rlrrllrlrlrrllrrrlllr

theorem part_rlrrllrlrlrrllrrrllr : start.r.l.r.r.l.l.r.l.r.l.r.r.l.l.r.r.r.l.l.r.ok := by
  apply Work.checked _ 0x6cd8dc9b4369b1b64db20dce26d91b2dce1b6704e5d8ec21aec76135ce88e716cd9b0d9b3609b2d6cd86b66c10366c6d361b36369b41b64dc8dd3b06e74137389b646cb7386e704e5d8ec202dc9b46b9d136e21b64db235ce26ba76106cb7386d9c139763b08e9c6ccda61ce3666cc1365b366c36c26cb5b361ad9b04733c783667386d8cdb1821b4d8db26d90da6d1ae7136c8374ec1b9d05b8d66cc366cd609b2dce1b9c139763b08e9d86cce661ce3666cc104
  decide +kernel

theorem part_rlrrllrlrlrrllrrrll : start.r.l.r.r.l.l.r.l.r.l.r.r.l.l.r.r.r.l.l.ok :=
  Work.join start.r.l.r.r.l.l.r.l.r.l.r.r.l.l.r.r.r.l.l (by decide +kernel) part_rlrrllrlrlrrllrrrlll part_rlrrllrlrlrrllrrrllr

theorem part_rlrrllrlrlrrllrrrlr : start.r.l.r.r.l.l.r.l.r.l.r.r.l.l.r.r.r.l.r.ok := by
  apply Work.checked _ 0x1b66c36366c36cd86e706cd82d9b1b361b36369b4136c6c6cd86d8d8d9b05b36366c366c6cd82366c6cd86cd8d9b06cd8da6d0da6c6d937206cd8d9b0d9b1b360d9b1b4d86cd8da6d01366cd86e706cd86cd9b0dce0d9b05b36369b4366c6d36826d8db0d9b0db86d86cd82d9b1b361b36366c11b36366c366c6cd82db26e46b9935ce886d4db236a6bc7104d9b1b361b36366c16d368db26d90da6d1ba744db8820
  decide +kernel

theorem part_rlrrllrlrlrrllrrrl : start.r.l.r.r.l.l.r.l.r.l.r.r.l.l.r.r.r.l.ok :=
  Work.join start.r.l.r.r.l.l.r.l.r.l.r.r.l.l.r.r.r.l (by decide +kernel) part_rlrrllrlrlrrllrrrll part_rlrrllrlrlrrllrrrlr

theorem part_rlrrllrlrlrrllrrrrll : start.r.l.r.r.l.l.r.l.r.l.r.r.l.l.r.r.r.r.l.l.ok := by
  apply Work.checked _ 0x1da3d0d8ed1c78c3ac75878f0758eb43b47a02ed19e8c73361d9b0eb43ad870e71cc136c9b9c46d4d5db0f086cdcc8f1c6b505ab6c64e716cd9b0e9b08da9d8cb66c6cd843b4672e8e6c647336a08f1e1d8f07674398758ec3b1c1d68e3d18ecd0eb4761ce07a336a399b0ead9987a1da3875a38f460e66c7475b0e398eb404
  decide +kernel

theorem part_rlrrllrlrlrrllrrrrlr : start.r.l.r.r.l.l.r.l.r.l.r.r.l.l.r.r.r.r.l.r.ok := by
  apply Work.checked _ 0x6d4db2366b990f466d91ccda82d5e29b2d6d86d846ce65b36321ccd5b628d9b04da6d1ae7136c86d936c8d7326ba76105b2f31b9c135d8ec23b1c5ccd9b0db1b09ce2d9b361b366c10d96b6c36c26cb6ce1b66c11ccb66c64f1e16ce366c36c6d8208d9b1b361da33c63c66c1b3638f466c7506d936c8d6a6bc710d9b646cd728356d8c9ccb66cd873611e38d99b309b35736323a604
  decide +kernel

theorem part_rlrrllrlrlrrllrrrrl : start.r.l.r.r.l.l.r.l.r.l.r.r.l.l.r.r.r.r.l.ok :=
  Work.join start.r.l.r.r.l.l.r.l.r.l.r.r.l.l.r.r.r.r.l (by decide +kernel) part_rlrrllrlrlrrllrrrrll part_rlrrllrlrlrrllrrrrlr

theorem part_rlrrllrlrlrrllrrrrr : start.r.l.r.r.l.l.r.l.r.l.r.r.l.l.r.r.r.r.r.ok := by
  apply Work.checked _ 0x1b36366c3671b360d9b0d9c6cd8738d9b06cd82da6d1b536c86cda366d904e71b361b366c1b361ce366c371b360d9b05b36369b4366c6d937208d9b1b361b36366c16cda366c366c6cd826cd8d9b0d9b1b360b69b46d936c86d372366b6410d99ac6cd86cd8d9b06cd86b66c3b0d9b30d9b1b360d9b05b36366c366c6cd82738d9b0e71b360d9b0e761b361ce366c1b360b66c6d4dcc86cd8d9b5046cd8d9b0d9b0b71b1ccd87398e9d04d9b1b361b36366c16cdb2366d4366c6cd820
  decide +kernel

theorem part_rlrrllrlrlrrllrrrr : start.r.l.r.r.l.l.r.l.r.l.r.r.l.l.r.r.r.r.ok :=
  Work.join start.r.l.r.r.l.l.r.l.r.l.r.r.l.l.r.r.r.r (by decide +kernel) part_rlrrllrlrlrrllrrrrl part_rlrrllrlrlrrllrrrrr

theorem part_rlrrllrlrlrrllrrr : start.r.l.r.r.l.l.r.l.r.l.r.r.l.l.r.r.r.ok :=
  Work.join start.r.l.r.r.l.l.r.l.r.l.r.r.l.l.r.r.r (by decide +kernel) part_rlrrllrlrlrrllrrrl part_rlrrllrlrlrrllrrrr

theorem part_rlrrllrlrlrrllrr : start.r.l.r.r.l.l.r.l.r.l.r.r.l.l.r.r.ok :=
  Work.join start.r.l.r.r.l.l.r.l.r.l.r.r.l.l.r.r (by decide +kernel) part_rlrrllrlrlrrllrrl part_rlrrllrlrlrrllrrr

theorem part_rlrrllrlrlrrllr : start.r.l.r.r.l.l.r.l.r.l.r.r.l.l.r.ok :=
  Work.join start.r.l.r.r.l.l.r.l.r.l.r.r.l.l.r (by decide +kernel) part_rlrrllrlrlrrllrl part_rlrrllrlrlrrllrr

theorem part_rlrrllrlrlrrll : start.r.l.r.r.l.l.r.l.r.l.r.r.l.l.ok :=
  Work.join start.r.l.r.r.l.l.r.l.r.l.r.r.l.l (by decide +kernel) part_rlrrllrlrlrrlll part_rlrrllrlrlrrllr

theorem part_rlrrllrlrlrrlrl : start.r.l.r.r.l.l.r.l.r.l.r.r.l.r.l.ok := by
  apply Work.checked _ 0x1
  decide +kernel

theorem part_rlrrllrlrlrrlrrll : start.r.l.r.r.l.l.r.l.r.l.r.r.l.r.r.l.l.ok := by
  apply Work.checked _ 0x6d4dcf0d88d9b50d9b51b360da9ad9b0d8e9c2db1b1b3611ad9c49b36a30db39c3673826db1b611b9e1c4dce39c371ce086e761b84dae635cc237326dc73878e106e70dce0d9b0f386e706cd82d9b1b361b36366c13b1c6cd87638d9b05b36366c366c6cd823b1b1ce1b3636c366c1b36366c366c6cd8366c6cd86cd8d9b0137339c1b1b4d85b3636366c26d8dc366c36c761b360b66c6cd86cd8d9b047363366c6cd8366c66cd8d9b020
  decide +kernel
