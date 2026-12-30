module

public import PeakReview.Proofs.BoxSmall.Part000

/-! Appendix B, small tree. Each hexadecimal instruction word describes one subtree
in preorder, low bit first. Its leaves are checked by reduction. This file covers
7375 leaves, numbered 7840 through 15214 from left to right. -/

@[expose] public section

namespace StatePeaks.Proof.FastBox.Direct.SmallProof

set_option maxHeartbeats 12000000
set_option maxRecDepth 16384

theorem pass_llllllrlrrrlrlll : small.l.l.l.l.l.l.r.l.r.r.r.l.r.l.l.l.ok := by
  apply Task.checked _ 0x1cdc369ccdb03678e1b70d6c6d80dc6f21b5a39ad980db1ce3986b63667306d366b0da6b366039974e26ad46b2d6c4d5a86ad9335a983ccc6ce399b3419d6366d09bb30cdd447339a399cc36731b60cd6a7473135cc9ccd8d9b066b536688732ad654d956aa0
  decide +kernel

theorem pass_llllllrlrrrlrllrl : small.l.l.l.l.l.l.r.l.r.r.r.l.r.l.l.r.l.ok := by
  apply Task.checked _ 0x1cdb383a6b71b1b40f31b371ce074d6b4d680e71bc8f40f19b8dc1b39c366c1b933726e436cc6c6b70d61b663636cc6b01ce370e71ce0d9ce1ae7035a66b4d686b4d68d5ad01cd6c8e9b2db1b1b03726e3367074d699ad368035b367071cb666d3426e35b0b9c47718e3ad24db317486ce63b0cd9b4d1ad984db1d16c8e66c6cd869b4d368d99b309b36358b640
  decide +kernel

theorem pass_llllllrlrrrlrllrr : small.l.l.l.l.l.l.r.l.r.r.r.l.r.l.l.r.r.ok := by
  apply Task.checked _ 0x6e370db1cdb80e71cdc0d9b3986d36730736c39b580db61c6d6c38738cd9b461d38ec9c3699b58c1cccdb1c6365cc8d666b34c6ad640
  decide +kernel

theorem pass_llllllrlrrrlrllr : small.l.l.l.l.l.l.r.l.r.r.r.l.r.l.l.r.ok :=
  Task.join small.l.l.l.l.l.l.r.l.r.r.r.l.r.l.l.r pass_llllllrlrrrlrllrl pass_llllllrlrrrlrllrr

theorem pass_llllllrlrrrlrll : small.l.l.l.l.l.l.r.l.r.r.r.l.r.l.l.ok :=
  Task.join small.l.l.l.l.l.l.r.l.r.r.r.l.r.l.l pass_llllllrlrrrlrlll pass_llllllrlrrrlrllr

theorem pass_llllllrlrrrlrlrl : small.l.l.l.l.l.l.r.l.r.r.r.l.r.l.r.l.ok := by
  apply Task.checked _ 0x1cd98d6cc36c6cd86d8e71b036cc6d46cd9a35b340e66b531b3a60d6c6ce61b19b29cce399cc36c6d8335a6b46c46b4e8d334e6731ae47319aa1b54e0
  decide +kernel

theorem pass_llllllrlrrrlrlrr : small.l.l.l.l.l.l.r.l.r.r.r.l.r.l.r.r.ok := by
  apply Task.checked _ 0x6d8e6cd839cd86d3673036cc6d987366c39b36035a6b473364d96c86cd8d5a9ad40d6e1b1ce366c36c6ce701b6366e0d8da6b46b4d6874e81b670d6e0d6cda1ce38e71b4d80e5ce39c1b636c1ad69ad0d9ad1b35a01cd8e6c36366d1c6ce635a0d9cc6cd86c6d68e34371b86e3706d8e1b4da369b43a71b4d87336981ce39c399ce0e98d69ad1b5a1ad68e806b64d4dc5b36c2738b6435b26a6cb69c4d9680
  decide +kernel

theorem pass_llllllrlrrrlrlr : small.l.l.l.l.l.l.r.l.r.r.r.l.r.l.r.ok :=
  Task.join small.l.l.l.l.l.l.r.l.r.r.r.l.r.l.r pass_llllllrlrrrlrlrl pass_llllllrlrrrlrlrr

theorem pass_llllllrlrrrlrl : small.l.l.l.l.l.l.r.l.r.r.r.l.r.l.ok :=
  Task.join small.l.l.l.l.l.l.r.l.r.r.r.l.r.l pass_llllllrlrrrlrll pass_llllllrlrrrlrlr

theorem pass_llllllrlrrrlrr : small.l.l.l.l.l.l.r.l.r.r.r.l.r.r.ok := by
  apply Task.checked _ 0x1b71cd8738e6e037360d6e39d0e71d3c0e786e3d01ad9ae4d40dd1c6ce635b30dc6e1b8e6c07366c1adb1b19ca73b0ce710f03e709ba6b46e81f24eae5307c786e8dd81e7035cb9397235a72d03e2f131e5580
  decide +kernel

theorem pass_llllllrlrrrlr : small.l.l.l.l.l.l.r.l.r.r.r.l.r.ok :=
  Task.join small.l.l.l.l.l.l.r.l.r.r.r.l.r pass_llllllrlrrrlrl pass_llllllrlrrrlrr

theorem pass_llllllrlrrrl : small.l.l.l.l.l.l.r.l.r.r.r.l.ok :=
  Task.join small.l.l.l.l.l.l.r.l.r.r.r.l pass_llllllrlrrrll pass_llllllrlrrrlr

theorem pass_llllllrlrrrrllll : small.l.l.l.l.l.l.r.l.r.r.r.r.l.l.l.l.ok := by
  apply Task.checked _ 0x6b4da3c353535a6a7361636673166b6628d72a72ad99435a6c4
  decide +kernel

theorem pass_llllllrlrrrrlllrl : small.l.l.l.l.l.l.r.l.r.r.r.r.l.l.l.r.l.ok := by
  apply Task.checked _ 0x1e38d353a71a6a35a59b4b0d6a9aad50
  decide +kernel

theorem pass_llllllrlrrrrlllrrl : small.l.l.l.l.l.l.r.l.r.r.r.r.l.l.l.r.r.l.ok := by
  apply Task.checked _ 0x6ad4e5a72d0d97272d1cdad35a0cdc636d5a866cc0
  decide +kernel

theorem pass_llllllrlrrrrlllrrrll : small.l.l.l.l.l.l.r.l.r.r.r.r.l.l.l.r.r.r.l.l.ok := by
  apply Task.checked _ 0x6cd8e393b1723b166c35a6a6b4d472d353666c6c8359a6b35835a69b34d68760e9669a9ab53658d97272c1d9a1ad69ac2359a6ce38d935b1c7235b1c7274b0759a1d69ac27a594cea4366726cce46dab50cdc636d19b306d58d69a9ad350e39b18da6b471b30d5a99a6c6cd361aad8d6c03a59a6b1ab3658d9672c0ec59a9ad1b2b53665c8d9c5c9ad2e41ad0
  decide +kernel

theorem pass_llllllrlrrrrlllrrrlr : small.l.l.l.l.l.l.r.l.r.r.r.r.l.l.l.r.r.r.l.r.ok := by
  apply Task.checked _ 0x1ab356a3659acb90dc366c6c369b46c6b0d99c6c9b38e3591ad8ce4d6c71c8763566b4d41ad3639b41ae58d68e6b435b039678b1ba586b563566cad41b361b3366c38762ce9635a395a9b334d91b33364d9c71c835b4d83666b4d68740d5a9cb4e5a1cb93968dd866cc6e33640e59b4b1ab51b56355ab0366c59ad8b91d8b3b161ad5a8d59b32d41b360
  decide +kernel

theorem pass_llllllrlrrrrlllrrrl : small.l.l.l.l.l.l.r.l.r.r.r.r.l.l.l.r.r.r.l.ok :=
  Task.join small.l.l.l.l.l.l.r.l.r.r.r.r.l.l.l.r.r.r.l pass_llllllrlrrrrlllrrrll pass_llllllrlrrrrlllrrrlr

theorem pass_llllllrlrrrrlllrrrr : small.l.l.l.l.l.l.r.l.r.r.r.r.l.l.l.r.r.r.r.ok := by
  apply Task.checked _ 0x6d8ed58678c6da33986d5a9cb4d438ed1c36b561c7380dd0dab3996870e6c6ccb539c71b1b21e1cda38399b999b26cb90dc3ac70dacd1b87383cb9361b66ac1d3b06d4dad0dc06d69ad1cb4e5a06dc5a72c36cd581b3635a6c71c9ad8b0e6ad4e56a0d6c6d80
  decide +kernel

theorem pass_llllllrlrrrrlllrrr : small.l.l.l.l.l.l.r.l.r.r.r.r.l.l.l.r.r.r.ok :=
  Task.join small.l.l.l.l.l.l.r.l.r.r.r.r.l.l.l.r.r.r pass_llllllrlrrrrlllrrrl pass_llllllrlrrrrlllrrrr

theorem pass_llllllrlrrrrlllrr : small.l.l.l.l.l.l.r.l.r.r.r.r.l.l.l.r.r.ok :=
  Task.join small.l.l.l.l.l.l.r.l.r.r.r.r.l.l.l.r.r pass_llllllrlrrrrlllrrl pass_llllllrlrrrrlllrrr

theorem pass_llllllrlrrrrlllr : small.l.l.l.l.l.l.r.l.r.r.r.r.l.l.l.r.ok :=
  Task.join small.l.l.l.l.l.l.r.l.r.r.r.r.l.l.l.r pass_llllllrlrrrrlllrl pass_llllllrlrrrrlllrr

theorem pass_llllllrlrrrrlll : small.l.l.l.l.l.l.r.l.r.r.r.r.l.l.l.ok :=
  Task.join small.l.l.l.l.l.l.r.l.r.r.r.r.l.l.l pass_llllllrlrrrrllll pass_llllllrlrrrrlllr

theorem pass_llllllrlrrrrllr : small.l.l.l.l.l.l.r.l.r.r.r.r.l.l.r.ok := by
  apply Task.checked _ 0x1b5ab50cf44db467239cb4d68e5c9cb41c75ab0c735672b0e3660d66b346e586e1d3386d6338d986ccd636668dab1b5871b31b38e360d6c71ce1d336d60d6c35b87039ad69a835ac6b51b83566ccb1cb3961ba1b340e6b56a0d59ccb1ab35586c3c566d8cb1b32cd9b161ba1b388
  decide +kernel

theorem pass_llllllrlrrrrll : small.l.l.l.l.l.l.r.l.r.r.r.r.l.l.ok :=
  Task.join small.l.l.l.l.l.l.r.l.r.r.r.r.l.l pass_llllllrlrrrrlll pass_llllllrlrrrrllr

theorem pass_llllllrlrrrrlr : small.l.l.l.l.l.l.r.l.r.r.r.r.l.r.ok := by
  apply Task.checked _ 0x76c33c4ed871e236ad4d871b631b56a6ad43c3b10
  decide +kernel

theorem pass_llllllrlrrrrl : small.l.l.l.l.l.l.r.l.r.r.r.r.l.ok :=
  Task.join small.l.l.l.l.l.l.r.l.r.r.r.r.l pass_llllllrlrrrrll pass_llllllrlrrrrlr

theorem pass_llllllrlrrrrrlll : small.l.l.l.l.l.l.r.l.r.r.r.r.r.l.l.l.ok := by
  apply Task.checked _ 0x74e8e9d0e6e0dc6c35a6c6b4d873361b34d46b3359a3568d5a1ad34cd83a6d8763730738e9b606e39d0e6c1ccce64d5a8d59ac9ad435a66c0
  decide +kernel

theorem pass_llllllrlrrrrrllr : small.l.l.l.l.l.l.r.l.r.r.r.r.r.l.l.r.ok := by
  apply Task.checked _ 0x6d8d8d98d9e38e4f1c721b8ec7672e41cec1cdad0e1d8dcb939720e760e735a1b806d9b0dcb36581cd8d9b0d9b1d8b35cc58366d1b3681e59b0d9d3acd0dd0dd1c37471c83b31b966835ac6cce96686b4d681b358e399cb3a58d687476626ce9672c6b43a3b311e62ce960da66b6360da66b4d61b360d66759a2d363661ab5986ad66360371cec1b9c1cd8dc1b68ec36d1c39c6c738c3a7474e1b363698399b1ccd1acd46b4d635a80
  decide +kernel

theorem pass_llllllrlrrrrrll : small.l.l.l.l.l.l.r.l.r.r.r.r.r.l.l.ok :=
  Task.join small.l.l.l.l.l.l.r.l.r.r.r.r.r.l.l pass_llllllrlrrrrrlll pass_llllllrlrrrrrllr

theorem pass_llllllrlrrrrrlr : small.l.l.l.l.l.l.r.l.r.r.r.r.r.l.r.ok := by
  apply Task.checked _ 0x1b3636c367372c1bc1b39d0db06ceb0d9b8f0f1c39db06e1cdc380dc6d9ac0e746e396762c1ccdb01d8e8e98d74b3e58c747988e86b6986b698d680e6c7370738e706e34d9a39c731b33643666b4d4d680e66ce706d86d8d8d399b4d86cd1aa359ad2c1b3639c73836738359ab4c6cd80
  decide +kernel

theorem pass_llllllrlrrrrrl : small.l.l.l.l.l.l.r.l.r.r.r.r.r.l.ok :=
  Task.join small.l.l.l.l.l.l.r.l.r.r.r.r.r.l pass_llllllrlrrrrrll pass_llllllrlrrrrrlr

theorem pass_llllllrlrrrrrr : small.l.l.l.l.l.l.r.l.r.r.r.r.r.r.ok := by
  apply Task.checked _ 0x6dc6e7036cd836d8dce06e6c0d9b33c71ce0736a6ae6681ccd9b1e3c39e039b3603e709b65b346d907ce136d68d81f1e1f0f079c0d9cce639c730d9b1ccd80f8f0f1b83ce06ce5c9cb91ad35a00
  decide +kernel

theorem pass_llllllrlrrrrr : small.l.l.l.l.l.l.r.l.r.r.r.r.r.ok :=
  Task.join small.l.l.l.l.l.l.r.l.r.r.r.r.r pass_llllllrlrrrrrl pass_llllllrlrrrrrr

theorem pass_llllllrlrrrr : small.l.l.l.l.l.l.r.l.r.r.r.r.ok :=
  Task.join small.l.l.l.l.l.l.r.l.r.r.r.r pass_llllllrlrrrrl pass_llllllrlrrrrr

theorem pass_llllllrlrrr : small.l.l.l.l.l.l.r.l.r.r.r.ok :=
  Task.join small.l.l.l.l.l.l.r.l.r.r.r pass_llllllrlrrrl pass_llllllrlrrrr

theorem pass_llllllrlrr : small.l.l.l.l.l.l.r.l.r.r.ok :=
  Task.join small.l.l.l.l.l.l.r.l.r.r pass_llllllrlrrl pass_llllllrlrrr

theorem pass_llllllrlr : small.l.l.l.l.l.l.r.l.r.ok :=
  Task.join small.l.l.l.l.l.l.r.l.r pass_llllllrlrl pass_llllllrlrr

theorem pass_llllllrl : small.l.l.l.l.l.l.r.l.ok :=
  Task.join small.l.l.l.l.l.l.r.l pass_llllllrll pass_llllllrlr

theorem pass_llllllrrll : small.l.l.l.l.l.l.r.r.l.l.ok := by
  apply Task.checked _ 0x73c761f078f08e7c8fc90db2dc479572e4c0f383b1d1d8e878f00e763b43c4f1e11cde32e647a1b589ca74e8e93c40
  decide +kernel

theorem pass_llllllrrlr : small.l.l.l.l.l.l.r.r.l.r.ok := by
  apply Task.checked _ 0x6e4de0cdc6ce71b1b8d81b36366738d8e71b01b72d0d9b365a06db23e3c363436e71c98771a73860e761b3ac035e7473a1ce39d81ae4dc683bd230d73b0d9d0e761b3b0397272e41dd2d183b8e760de0dc6e1e3c07e627b11b06b39e61b35b078db606e363c780f98ba4eb1788e03cc5d27663a3b31d00e74749e39d066cd8d9c66cd8e660d9a6b4cd983672cd9986cd59acc0d6d51d5a61ad31b3ac39d01b335acb59a356a1d1ad26ccd9ad1a6db0d86ae43ab530d75311d2d3a6680
  decide +kernel

theorem pass_llllllrrl : small.l.l.l.l.l.l.r.r.l.ok :=
  Task.join small.l.l.l.l.l.l.r.r.l pass_llllllrrll pass_llllllrrlr

theorem pass_llllllrrrl : small.l.l.l.l.l.l.r.r.r.l.ok := by
  apply Task.checked _ 0x1f8e708f9c7384379c2e786d36b41e701b5ea38e4c0
  decide +kernel
